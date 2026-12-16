"""Tests for the transition between two replay segments. No proof execution."""
import hashlib
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_extension as ext
import hol_set_sources
from test_hol_knot_next_types import select


def registered(prior, units):
    for index, name in enumerate(units):
        yield 'NEXT_LOADING\t' + name
        if name == ext.AUDITOR:
            yield 'NEXT_COMPLETE'
        if name == ext.TERMINAL:
            yield 'NEXT_END'
        yield '\t'.join(['NEXT_UNITS', name] + sorted(prior + units[:index+1]))


class WildcardEdits(unittest.TestCase):
    def test_only_reviewed_hol_tokens(self):
        raw = b'(* `| _->x` *) "\x60| _->y\x60" | _->z `| _->foo | _ ->foo | ELam A body,_->bar`'
        staged, offsets = ext.wildcards.separate(raw, 136)
        self.assertEqual(staged, raw.replace(b'_->foo', b'_ ->foo').replace(b',_->bar', b',_ ->bar'))
        self.assertEqual(ext.wildcards.restore(staged, offsets), raw)
        with self.assertRaisesRegex(ValueError, 'wildcard inverse'):
            ext.wildcards.restore(staged, [offsets[0] + 1])
        for bad in (raw.replace(b'_->foo', b'_ ->foo'), raw + b' `| _->extra`'):
            with self.assertRaisesRegex(ValueError, 'wrong wildcard count'):
                ext.wildcards.separate(bad, 136)

    def test_reviewed_dot_negations(self):
        w = ext.wildcards
        plan = select(111, 166)
        files = {r['unit'].lower() + '.ml': ext.stage_source(r) for r in plan['ordered_sources']}
        w.stage(plan, files)
        changed = {r['order'] for r in plan['ordered_sources'] if 'dot_insertion' in r['source']}
        self.assertEqual(changed, {119, 124, 125, 126, 134, 147})
        for i in changed:
            row = plan['ordered_sources'][i-111]
            before, _ = w.separate(ext.stage_source(row), i)
            spaced, offset = w.separate_dot(before, i)
            self.assertEqual(files[row['unit'].lower() + '.ml'], spaced)
            self.assertEqual(row['source']['dot_insertion'], offset)
            self.assertEqual(spaced, before.replace(b'.~', b'. ~'))
            with self.assertRaisesRegex(ValueError, 'dot inverse'):
                w.restore_dot(spaced, offset + 1)
            for bad in (before + before, spaced, b'(* ' + before + b' *)'):
                with self.assertRaisesRegex(ValueError, 'dot'):
                    w.separate_dot(bad, i)

    def test_dot_observer_uses_original_term(self):
        for i in (119, 125):
            plan = select(i, i)
            row, = plan['ordered_sources']
            files = {row['unit'].lower() + '.ml': ext.stage_source(row)}
            bindings = plan['expected_exact_declaration_bindings'] + plan['expected_exact_exports']
            target, = [q for q in bindings if q['name'] == ext.wildcards.DOT_NEGATIONS[i]]
            target['quotation'] = target['quotation'].replace('.~', '.')
            target['quotation_sha256'] = hashlib.sha256(target['quotation'].encode()).hexdigest()
            with self.assertRaisesRegex(ValueError, 'dot quotation'):
                ext.wildcards.stage(plan, files)

    def test_projection_negation_spacing(self):
        plan = select(118, 118)
        row, = plan['ordered_sources']
        source = ext.stage_source(row)
        spaced, offset = ext.wildcards.separate_negation(source)
        self.assertEqual(spaced, source.replace(b')->~(', b')-> ~('))
        self.assertEqual(ext.wildcards.restore_negation(spaced, offset), source)
        with self.assertRaisesRegex(ValueError, 'projection inverse'):
            ext.wildcards.restore_negation(spaced, offset + 1)
        for bad in (source + source, spaced, b'(* ' + ext.wildcards.ARROW + b' *)'):
            with self.assertRaisesRegex(ValueError, 'projection arrow'):
                ext.wildcards.separate_negation(bad)
        binding, = [b for b in plan['expected_exact_declaration_bindings']
                    if b['name'] == ext.wildcards.PROJECTION]
        binding['quotation'] = binding['quotation'].replace('->~', '->')
        binding['quotation_sha256'] = hashlib.sha256(binding['quotation'].encode()).hexdigest()
        with self.assertRaisesRegex(ValueError, 'projection quotation'):
            ext.wildcards.stage(plan, {row['unit'].lower() + '.ml': source})

    def test_mismatched_independent_observer(self):
        plan = select(112, 112)
        row, = plan['ordered_sources']
        files = {row['unit'].lower() + '.ml': ext.stage_source(row)}
        target = plan['expected_exact_declaration_bindings'][0]
        target['quotation'] += ' '
        target['quotation_sha256'] = hashlib.sha256(target['quotation'].encode()).hexdigest()
        with self.assertRaisesRegex(ValueError, 'differs from observer'):
            ext.wildcards.stage(plan, files)

    def test_staged_sources_and_observer(self):
        plan = select(111, 166)
        files = {row['unit'].lower() + '.ml': ext.stage_source(row) for row in plan['ordered_sources']}
        previous = dict(files)
        ext.wildcards.stage(plan, files)
        total = 0
        for row in plan['ordered_sources']:
            data = row['source']
            path = row['unit'].lower() + '.ml'
            offsets = data.get('wildcard_insertions', [])
            staged = files[path]
            if row['order'] == 118:
                staged = ext.wildcards.restore_negation(staged, data['negation_insertion'])
            else:
                self.assertNotIn('negation_insertion', data)
            if row['order'] in ext.wildcards.DOT_NEGATIONS:
                staged = ext.wildcards.restore_dot(staged, data['dot_insertion'])
            else:
                self.assertNotIn('dot_insertion', data)
            self.assertEqual(ext.wildcards.restore(staged, offsets), previous[path])
            self.assertEqual(hashlib.sha256(files[path]).hexdigest(), data.get('staged_sha256', data['sha256']))
            total += len(offsets)
        # The new eta proof removes one tactic-local match in row 132.
        self.assertEqual(total, 61)
        code = ext.knot.render(plan, 'NEXT_')
        for table, count in [('expected_exact_exports', 7), ('expected_exact_declaration_bindings', 38)]:
            changed = [row for row in plan[table] if 'historical_quotation' in row]
            self.assertEqual(len(changed), count)
            for row in changed:
                self.assertIn(json.dumps(row['quotation']).encode(), code)
                self.assertNotIn(json.dumps(row['historical_quotation']).encode(), code)
                original = row['quotation'].replace('_ ->', '_->')
                if row['name'] == ext.wildcards.PROJECTION:
                    self.assertEqual(original.count(')-> ~('), 1)
                    original = original.replace(')-> ~(', ')->~(')
                if row['name'] in ext.wildcards.DOT_NEGATIONS.values():
                    self.assertEqual(original.count('. ~'), 1)
                    original = original.replace('. ~', '.~')
                self.assertEqual(original, row['historical_quotation'])
                for prefix in ('', 'historical_'):
                    self.assertEqual(hashlib.sha256(row[prefix+'quotation'].encode()).hexdigest(),
                                     row[prefix+'quotation_sha256'])


class Extension(unittest.TestCase):
    def test_tactic_inverses_and_original_statements(self):
        plan = select(111, 166)
        seen = set()
        for row in plan['ordered_sources']:
            src, name = row['source'], row['unit']
            original = ext.knot.sources.local(src['path']).read_bytes()
            staged = ext.stage_source(row)
            if name not in ext.STAGED_TACTICS:
                self.assertEqual(staged, original)
                self.assertNotIn('staged_sha256', src)
                continue
            seen.add(name)
            digest, edits = ext.STAGED_TACTICS[name]
            restored = staged
            for new, old in reversed(edits):
                self.assertEqual(restored.count(new), 1)
                restored = restored.replace(new, old)
            self.assertEqual(restored, original)
            self.assertEqual(hashlib.sha256(original).hexdigest(), src['historical_sha256'])
            self.assertEqual(hashlib.sha256(staged).hexdigest(), digest)
            self.assertEqual(src['staged_sha256'], digest)
            self.assertNotIn(b'MEM_REVERSE', staged)
            self.assertNotIn(b'option_CASES', staged)
            for pattern in (ext.knot.sources.QUOTED, ext.knot.sources.DATATYPE):
                self.assertEqual(pattern.findall(original.decode()), pattern.findall(staged.decode()))
        self.assertEqual(seen, set(ext.STAGED_TACTICS))
        self.assertIn('Source_cached_instantiation_cache', seen)
        self.assertIn('Source_cached_comparison_lists', seen)

    def test_whnf_replay_uses_the_verified_diagnostic_candidate(self):
        row, = select(114, 114)['ordered_sources']
        folder = Path(__file__).resolve().parent / 'evidence/hol-whnf-trials-v1'
        with tarfile.open(folder / 'trials.tar.gz') as trials:
            candidate = trials.extractfile('candidate-f/source_cached_whnf_loop.ml').read()
            trial = json.load(trials.extractfile('tmppk75ltdh/trial.json'))
            receipts = [json.load(trials.extractfile(p)) for p in trials.getnames()
                        if p.startswith('tmppk75ltdh/evidence/') and p.endswith('/receipt.json')]
        self.assertEqual(len(receipts), 2)
        self.assertEqual(len(trial['targets']), 17)
        self.assertEqual(len(trial['omitted_114']), 1)
        for receipt in receipts:
            self.assertEqual(receipt['exit_code'], 0)
            self.assertEqual(receipt['status'], 'command_passed_not_proof_accepted')
            hashes = [v for p,v in receipt['inputs'].items()
                      if p.endswith('/candidate-f/source_cached_whnf_loop.ml')]
            self.assertEqual(hashes, [hashlib.sha256(candidate).hexdigest()])
        # Trial F stops immediately before the memo wrapper.
        staged = ext.stage_source(row)
        proofs = [m for m in ext.knot.sources.QUOTED.finditer(staged.decode())
                  if m[2].startswith('prove')]
        self.assertEqual(trial['targets'][8:], [row['unit'] + '.' + m[1] for m in proofs[:-1]])
        self.assertEqual(trial['omitted_114'], [proofs[-1][1]])
        self.assertEqual(proofs[-1][1], 'SOURCE_CACHED_MEMO_WHNF')
        revised, old = ext.STAGED_TACTICS[row['unit']][1][-1]
        start = proofs[-1].end() + 2
        self.assertEqual(staged[:start], candidate[:start])
        self.assertEqual(staged[start:staged.index(b');;', start)], revised)
        self.assertEqual(staged.count(revised), 1)
        self.assertEqual(staged.replace(revised, old), candidate)

    def test_omitted_tactic_or_changed_statement(self):
        row, = select(111, 111)['ordered_sources']
        name = row['unit']
        digest, edits = ext.STAGED_TACTICS[name]
        with patch.dict(ext.STAGED_TACTICS, {name: (digest, edits[:-1])}):
            with self.assertRaisesRegex(ValueError, 'wrong staged source'):
                ext.stage_source(row)
        staged = ext.stage_source(row)
        change = (b'source_cachedInstCap=32000001', b'source_cachedInstCap=32000000')
        digest = hashlib.sha256(staged.replace(change[1], change[0])).hexdigest()
        with patch.dict(ext.STAGED_TACTICS, {name: (digest, edits + [change])}):
            with self.assertRaisesRegex(ValueError, 'quoted statement'):
                ext.stage_source(row)

    def test_comparison_replay_matches_both_row_115_diagnostics(self):
        plan = select(115, 115)
        row, = plan['ordered_sources']
        filename = row['unit'].lower() + '.ml'
        files = {filename: ext.stage_source(row)}
        ext.wildcards.stage(plan, files)
        digest = hashlib.sha256(files[filename]).hexdigest()
        folder = Path(__file__).resolve().parent / 'evidence/hol-comparison-focus-v1'
        with tarfile.open(folder / 'trials.tar.gz') as trials:
            for build, directory in [('tmpht81x3rm', 'cmp-proposed/spine'), ('tmp3ysiic73', 'irrel-a')]:
                path = directory + '/' + filename
                self.assertEqual(files[filename], trials.extractfile(path).read())
                trial = json.load(trials.extractfile(build + '/trial.json'))
                names = [t.split('.')[1] for t in trial['targets'] if t.startswith(row['unit'] + '.')]
                self.assertEqual(names, [e['local_name'] for e in plan['expected_exact_exports']])
                self.assertEqual(len(names), 6)
                receipts = sorted(p for p in trials.getnames() if p.startswith(build + '/evidence/')
                                  and p.endswith('/receipt.json'))
                self.assertEqual(len(receipts), 2)
                for p in receipts:
                    r = json.load(trials.extractfile(p))
                    self.assertEqual([v for k,v in r['inputs'].items() if k.endswith('/' + path)], [digest])
                self.assertEqual(r['status'], 'command_failed')
                log = trials.extractfile(receipts[-1].replace('receipt.json','command.log')).read()
                self.assertEqual(hashlib.sha256(log).hexdigest(), r['evidence_files']['command.log'])
                found = [s.split(':')[-1] for s in log.decode(errors='replace').splitlines()
                         if s.startswith('B113_OK ' + row['unit'] + ':') and s.split(':')[-1] in names]
                self.assertEqual(found, names)

    def test_irrelevance_replay_matches_all_eleven_passing_proofs(self):
        plan = select(116, 116)
        row, = plan['ordered_sources']
        filename = row['unit'].lower() + '.ml'
        files = {filename: ext.stage_source(row)}
        ext.wildcards.stage(plan, files)
        digest = hashlib.sha256(files[filename]).hexdigest()
        folder = Path(__file__).resolve().parent / 'evidence/hol-irrelevance-focus-v1'
        with tarfile.open(folder / 'trials.tar.gz') as trials:
            path = 'irrel-b-direct/' + filename
            self.assertEqual(files[filename], trials.extractfile(path).read())
            build = 'tmpaxpjre94'
            trial = json.load(trials.extractfile(build + '/trial.json'))
            names = [t.split('.')[1] for t in trial['targets'] if t.startswith(row['unit'] + '.')]
            self.assertEqual(names, [e['local_name'] for e in plan['expected_exact_exports']])
            self.assertEqual(len(names), 11)
            receipts = sorted(p for p in trials.getnames() if p.startswith(build + '/evidence/')
                              and p.endswith('/receipt.json'))
            self.assertEqual(len(receipts), 2)
            for p in receipts:
                r = json.load(trials.extractfile(p))
                self.assertEqual([v for k,v in r['inputs'].items() if k.endswith('/' + path)], [digest])
                self.assertEqual(r['status'], 'command_passed_not_proof_accepted')
                self.assertEqual(r['exit_code'], 0)
            log = trials.extractfile(receipts[-1].replace('receipt.json', 'command.log')).read()
            self.assertEqual(hashlib.sha256(log).hexdigest(), r['evidence_files']['command.log'])
            observed = [s for s in log.decode(errors='replace').splitlines() if s.startswith('B113_')]
            expected = ['B113_' + op + ' ' + tag for tag in trial['events'] for op in ('TRY', 'OK')]
            self.assertEqual(observed, expected + ['B113_END'])
            found = [s.split(':')[-1] for s in observed
                     if s.startswith('B113_OK ' + row['unit'] + ':') and s.split(':')[-1] in names]
            self.assertEqual(found, names)

    def test_fabrication_replay_matches_all_four_passing_proofs(self):
        plan = select(117, 117)
        row, = plan['ordered_sources']
        filename = row['unit'].lower() + '.ml'
        files = {filename: ext.stage_source(row)}
        ext.wildcards.stage(plan, files)
        digest = hashlib.sha256(files[filename]).hexdigest()
        folder = Path(__file__).resolve().parent / 'evidence/hol-post-116-focus-v1'
        with tarfile.open(folder / 'trial-b.tar.gz') as trials:
            path = 'after116/fabrication-c/' + filename
            self.assertEqual(files[filename], trials.extractfile(path).read())
            build = 'after116/proj-b/tmp29nx3x1b'
            trial = json.load(trials.extractfile(build + '/trial.json'))
            names = [t.split('.')[1] for t in trial['targets'] if t.startswith(row['unit'] + '.')]
            self.assertEqual(names, [e['local_name'] for e in plan['expected_exact_exports']])
            self.assertEqual(len(names), 4)
            receipts = sorted(p for p in trials.getnames() if p.startswith(build + '/evidence/')
                              and p.endswith('/receipt.json'))
            self.assertEqual(len(receipts), 2)
            for i, p in enumerate(receipts):
                r = json.load(trials.extractfile(p))
                self.assertEqual([v for k,v in r['inputs'].items() if k.endswith('/' + path)], [digest])
                self.assertEqual(r['status'], ['command_passed_not_proof_accepted', 'command_failed'][i])
                self.assertEqual(r['exit_code'] == 0, i == 0)
            log = trials.extractfile(receipts[-1].replace('receipt.json', 'command.log')).read()
            self.assertEqual(hashlib.sha256(log).hexdigest(), r['evidence_files']['command.log'])
            observed = [s for s in log.decode(errors='replace').splitlines() if s.startswith('B113_')]
            expected = ['B113_' + op + ' ' + tag for tag in trial['events'] for op in ('TRY', 'OK')]
            self.assertEqual(observed, expected[:len(observed)])
            self.assertEqual(observed[-1], 'B113_TRY Source_cached_major_rescue:27:SOURCE_INDEXED_TOWER_SLOTS')
            found = [s.split(':')[-1] for s in observed
                     if s.startswith('B113_OK ' + row['unit'] + ':') and s.split(':')[-1] in names]
            self.assertEqual(found, names)


    def test_major_replay_matches_nine_passing_proofs_without_trace_tactics(self):
        plan = select(119, 119)
        row, = plan['ordered_sources']
        filename = row['unit'].lower() + '.ml'
        files = {filename: ext.stage_source(row)}
        ext.wildcards.stage(plan, files)
        data = files[filename]
        folder = Path(__file__).resolve().parent / 'evidence/hol-major-focus-v1'
        with tarfile.open(folder / 'trial-major-119-c.tar.gz') as trials:
            path = 'hol-major-ctor/' + filename
            candidate = trials.extractfile(path).read()
            digest = hashlib.sha256(candidate).hexdigest()
            self.assertEqual(digest, 'ad29ebd59abe9a2b3ff8128671ec2ce323882ebe1c3dc1585e6ffc3caba1d081')
            # The six logging calls are the identity tactic. The two final FIRST
            # alternatives only print a goal and fail if every other tactic failed.
            logger = (b'  let mark label g =\n'
                      br'    Printf.printf "\nMAJOR_STAGE %s\n%!" label;' b'\n'
                      b'    print_goal g; Format.pp_print_flush Format.std_formatter (); ALL_TAC g in\n')
            self.assertEqual(candidate.count(logger), 1)
            cleaned = candidate.replace(logger, b'')
            for tag in (b'guards', b'K bind', b'E bind', b'nested', b'witnesses', b'last'):
                step = b'mark "' + tag + b'" THEN '
                self.assertEqual(cleaned.count(step), 1)
                cleaned = cleaned.replace(step, b'')
            fallback = b';\n    PRINT_GOAL_TAC THEN NO_TAC]);;'
            self.assertEqual(cleaned.count(fallback), 2)
            self.assertEqual(data, cleaned.replace(fallback, b']);;'))
            self.assertNotIn(b'PRINT_GOAL_TAC', data)
            self.assertNotIn(b'MAJOR_STAGE', data)
            build = 'hol-batch-next/tmpdu6uagtr'
            raw = trials.extractfile(build + '/trial.json').read()
            trial = json.loads(raw)
            self.assertEqual(trial['targets'], [e['name'] for e in plan['expected_exact_exports']])
            self.assertEqual(len(trial['targets']), 9)
            receipts = sorted(p for p in trials.getnames() if p.startswith(build + '/evidence/')
                              and p.endswith('/receipt.json'))
            self.assertEqual(len(receipts), 2)
            for p in receipts:
                r = json.load(trials.extractfile(p))
                for rel, expected in [(path, digest), (build + '/trial.json', hashlib.sha256(raw).hexdigest())]:
                    self.assertEqual([v for k,v in r['inputs'].items() if k.endswith('/' + rel)], [expected])
                self.assertEqual(r['status'], 'command_passed_not_proof_accepted')
                self.assertEqual(r['exit_code'], 0)
                log = trials.extractfile(p.replace('receipt.json', 'command.log')).read()
                self.assertEqual(hashlib.sha256(log).hexdigest(), r['evidence_files']['command.log'])
            observed = [s for s in log.decode(errors='replace').splitlines() if s.startswith('B113_')]
            expected = ['B113_' + op + ' ' + tag for tag in trial['events'] for op in ('TRY', 'OK')]
            self.assertEqual(observed, expected + ['B113_END'])
            names = [e['local_name'] for e in plan['expected_exact_exports']]
            self.assertEqual([s.split(':')[-1] for s in observed if s.startswith('B113_OK ' + row['unit'] + ':')
                              and s.split(':')[-1] in names], names)

    def test_iota_replay_matches_all_24_passing_proofs_without_tracing(self):
        plan = select(120, 122)
        files = {r['unit'].lower() + '.ml': ext.stage_source(r) for r in plan['ordered_sources']}
        ext.wildcards.stage(plan, files)
        build = 'hol-120-b/tmpvlwx4x2w'
        archive = Path(__file__).resolve().parent / 'evidence/hol-iota-focus-v1/trial-iota-g.tar.gz'
        self.assertEqual(hashlib.sha256(archive.read_bytes()).hexdigest(),
                         '6c5a4c3c3f99742bc7c94ef8789e4a9995870047ffb1d5a182193ff8c8fa70f6')
        with tarfile.open(archive) as trials:
            inputs = {}

            def read_input(path):
                data = trials.extractfile(path).read()
                inputs[path] = hashlib.sha256(data).hexdigest()
                return data.decode()

            trial = json.loads(read_input(build + '/trial.json'))
            self.assertFalse(trial['proof_acceptance'] or trial['full_port_complete'])
            self.assertTrue(trial['independent'] and trial['trace'])
            self.assertEqual(trial['targets'], [e['name'] for e in plan['expected_exact_exports']])
            self.assertEqual(len(trial['targets']), 24)
            self.assertEqual(len(trial['events']), 568)
            self.assertEqual(trial['prerequisite_proofs'], 150)
            selected = []
            for row in plan['ordered_sources']:
                unit = row['unit']
                name = unit.lower() + '.ml'
                candidate = read_input('hol-120-g/candidates/' + name)
                generated = read_input(build + '/' + name)
                cleaned = candidate
                if row['order'] == 120:
                    # Keep NO_TAC inside the local "pure" tactic. TRY uses it to
                    # detect an unsolved goal and dispatch the non-pure cases.
                    for old, new, n in [
                        (' THEN PRINT_GOAL_TAC THEN NO_TAC);;', ');;', 2),
                        ('(FIRST_ASSUM ACCEPT_TAC ORELSE (PRINT_GOAL_TAC THEN NO_TAC))',
                         'FIRST_ASSUM ACCEPT_TAC', 1),
                        (' THEN PRINT_GOAL_TAC', '', 6),
                    ]:
                        self.assertEqual(cleaned.count(old), n)
                        cleaned = cleaned.replace(old, new)
                self.assertNotIn('PRINT_GOAL_TAC', cleaned)
                self.assertEqual(files[name], cleaned.encode())
                # The diagnostic driver wraps individual MESON calls in a logger.
                # Compare each compiled proof and its independent conclusion check.
                for i, line in enumerate(candidate.splitlines(), 1):
                    if 'MESON_TAC' in line:
                        step = f'(lane_search "{name}:{i} MESON_TAC" MESON_TAC)'
                        self.assertEqual(generated.count(step), 1)
                        generated = generated.replace(step, 'MESON_TAC')
                self.assertNotIn('lane_search', generated)
                for m in ext.knot.sources.QUOTED.finditer(candidate):
                    tag = unit + ':' + str(candidate.count('\n', 0, m.start()) + 1) + ':' + m[1]
                    selected.append(tag)
                    body = candidate[m.start():candidate.index(';;', m.end())]
                    if m[2].startswith('prove'):
                        check = f' in\n       let () = chained_check "{tag}" `{m[3]}` {m[1]} in'
                        self.assertEqual(generated.count(body + check), 1)
                    else:
                        self.assertEqual(generated.count(body + ';;'), 1)
            self.assertEqual(len(selected), 39)
            self.assertEqual(trial['events'][-len(selected):], selected)
            receipts = sorted(p for p in trials.getnames() if p.startswith(build + '/evidence/')
                              and p.endswith('/receipt.json'))
            self.assertEqual(len(receipts), 2)
            for path in receipts:
                receipt = json.load(trials.extractfile(path))
                self.assertEqual(receipt['status'], 'command_passed_not_proof_accepted')
                self.assertEqual(receipt['exit_code'], 0)
                self.assertFalse(receipt['proof_acceptance'] or receipt['full_port_complete'])
                for rel, expected in inputs.items():
                    self.assertEqual([v for k, v in receipt['inputs'].items() if k.endswith('/' + rel)], [expected])
                log = trials.extractfile(path.replace('receipt.json', 'command.log')).read()
                self.assertEqual(hashlib.sha256(log).hexdigest(), receipt['evidence_files']['command.log'])
            observed = [s for s in log.decode(errors='replace').splitlines() if s.startswith('B113_')]
            expected = ['B113_' + op + ' ' + tag for tag in trial['events'] for op in ('TRY', 'OK')]
            self.assertEqual(observed, expected + ['B113_END'])

    def test_projection_replay_matches_all_six_passing_proofs(self):
        plan = select(118, 118)
        row, = plan['ordered_sources']
        filename = row['unit'].lower() + '.ml'
        files = {filename: ext.stage_source(row)}
        ext.wildcards.stage(plan, files)
        digest = hashlib.sha256(files[filename]).hexdigest()
        folder = Path(__file__).resolve().parent / 'evidence/hol-structural-focus-v1'
        with tarfile.open(folder / 'trial-c.tar.gz') as trials:
            path = 'after116/proj-b/' + filename
            self.assertEqual(files[filename], trials.extractfile(path).read())
            build = 'after116/proj-b/tmpp97gm51c'
            trial = json.load(trials.extractfile(build + '/trial.json'))
            names = [t.split('.')[1] for t in trial['targets'] if t.startswith(row['unit'] + '.')]
            self.assertEqual(names, [e['local_name'] for e in plan['expected_exact_exports']])
            self.assertEqual(len(names), 6)
            receipts = sorted(p for p in trials.getnames() if p.startswith(build + '/evidence/')
                              and p.endswith('/receipt.json'))
            self.assertEqual(len(receipts), 2)
            for p in receipts:
                r = json.load(trials.extractfile(p))
                self.assertEqual([v for k,v in r['inputs'].items() if k.endswith('/' + path)], [digest])
                self.assertEqual(r['status'], 'command_passed_not_proof_accepted')
                self.assertEqual(r['exit_code'], 0)
            log = trials.extractfile(receipts[-1].replace('receipt.json', 'command.log')).read()
            self.assertEqual(hashlib.sha256(log).hexdigest(), r['evidence_files']['command.log'])
            observed = [s for s in log.decode(errors='replace').splitlines() if s.startswith('B113_')]
            expected = ['B113_' + op + ' ' + tag for tag in trial['events'] for op in ('TRY', 'OK')]
            self.assertEqual(observed, expected + ['B113_END'])
            found = [s.split(':')[-1] for s in observed
                     if s.startswith('B113_OK ' + row['unit'] + ':') and s.split(':')[-1] in names]
            self.assertEqual(found, names)

    def test_comparison_list_bad_tactics(self):
        row, = select(115, 115)['ordered_sources']
        name = row['unit']
        digest, [(new, old), *remaining] = ext.STAGED_TACTICS[name]
        for pair, error in [((new, old + b'x'), 'historical tactic'),
                            ((b'ALL_TAC', old), 'ambiguous tactic inverse'),
                            ((new + b' ', old), 'wrong staged source')]:
            with patch.dict(ext.STAGED_TACTICS, {name: (digest, [pair, *remaining])}):
                with self.assertRaisesRegex(ValueError, error):
                    ext.stage_source(row)

    def test_label_substitution_does_not_rename_theorems(self):
        plan = select(111, 166)
        src = ext.knot.render(plan, 'NEXT_')
        self.assertIn(b'NEXT_COMPLETE', src)
        self.assertNotIn(b'KNOT_COMPLETE', src)
        self.assertIn(b'KNOT_', src)
        for binding in plan['expected_exact_exports'] + plan['expected_exact_declaration_bindings']:
            self.assertIn(json.dumps(binding['name']).encode(), src)
            self.assertIn(json.dumps(binding['quotation']).encode(), src)

    def test_missing_support_or_wrong_order(self):
        for units in ([], [ext.knot.TERMINAL], [ext.knot.TERMINAL, ext.knot.ARITH_UNIT]):
            with self.assertRaisesRegex(ValueError, 'preceding knot'):
                ext.extension(units, {}, 166)

    def test_duplicate_input(self):
        with self.assertRaisesRegex(ValueError, 'conflicting'):
            ext.bind({str(ext.CACHE): '0'*64}, ext.PINS)

    @unittest.skipUnless(Path(json.loads(hol_set_sources.RECOVERY.read_bytes())['archive']).is_file(),
                         'requires the pinned HOL release archive')
    def test_set_audit_uses_hol_syntax(self):
        rows = json.loads(ext.knot.sources.PLAN.read_bytes())['ordered_units']
        names = {row['unit'] for row in rows[:110]}
        names.update(rows[110]['dependency_units'])
        prior = sorted(names) + [ext.knot.ARITH_UNIT, ext.knot.TERMINAL]
        _, _, units, opens = ext.extension(prior, {}, 111)
        template = dict(command=['ocamlc', '-c', 'a.ml', '-o', 'a.cmo'], seconds=90)
        hol = dict(command=['ocamlc', '-pp', 'pa_j', '-c', 'a.ml', '-o', 'a.cmo'], seconds=90)
        jobs = ext.s3.commands(Path('build'), [{}, template, {}, hol, {}, {}, {}], units, opens)
        for unit, job in zip(units, jobs[1:-3], strict=True):
            self.assertEqual(job['label'], 'compile_' + unit)
            self.assertEqual('-pp' in job['command'], unit != ext.TERMINAL)

    def test_range(self):
        for end in (110, 167):
            with self.assertRaisesRegex(ValueError, 'outside'):
                ext.extension([ext.knot.ARITH_UNIT, ext.knot.TERMINAL], {}, end)

    def test_continuation(self):
        units = ext.SUPPORT + ['Source_test', ext.AUDITOR, ext.TERMINAL]
        code = ext.continuation(units)
        self.assertIn(b'NEXT_LOADING', code)
        self.assertIn(b'if name = "Hol_knot_cache_arithmetic" then emit_state "AFTER_SETS";', code)
        self.assertEqual(code.count(b'emit_state "NEXT"'), 1)
        self.assertNotIn(b'@@', code)


class JoinedTrace(unittest.TestCase):
    """Use a real archived set trace inside a synthetic empty source extension.

    This checks framing, phases and deltas only. The test constructs neither
    a successful proof receipt nor an accepted predecessor.
    """
    @classmethod
    def setUpClass(cls):
        cls.limit = sys.getrecursionlimit()
        sys.setrecursionlimit(max(cls.limit, 10000))
        archive = ext.CLOUD / 'evidence/hol-set-audit-trials-v1/diagnostics.tar.gz'
        assert ext.sha(archive) == 'd7775c9930c829aae47c939e6ceaa04ec1a345e37695a7f42ef697110b63d99e'
        with tarfile.open(archive) as tar:
            member = ('hol-set-audit-diagnostics/tmpyf6enj7q/evidence/'
                      '20261214T203136-0c669e7af4694925ab792b150ff9d28e/command.log')
            trace = tar.extractfile(member).read().decode().splitlines()
        cls.raw = [row for row in trace if row.startswith('HSET_')]
        cls.prior = ['Lib']
        cls.units = ext.SUPPORT + ['Source_test', ext.AUDITOR, ext.TERMINAL]
        cls.plan = dict(first=111, last=111, expected_exact_exports=[],
                        expected_exact_declaration_bindings=[], expected_type_bindings=[],
                        expected_type_witnesses=[], finite_sets=hol_set_sources.prepare()[0])
        cls.support = list(registered(cls.prior, ext.SUPPORT))
        cls.support[5:5] = cls.raw
        cls.before, cls.after, _ = ext.sets.audit(cls.raw, cls.plan['finite_sets'])

    @classmethod
    def tearDownClass(cls):
        sys.setrecursionlimit(cls.limit)

    def state(self, name, new=True):
        phase = 'AFTER' if new else 'BEFORE'
        for row in self.raw:
            fields = row.split('\t')
            if fields[:2] == ['HSET_STATE', phase]:
                yield '\t'.join(['CLOUD_STAGE2_STATE_' + fields[2], name] + fields[3:])
            if fields[:2] == ['HSET_STATE_END', phase]:
                yield '\t'.join(['CLOUD_STAGE2_STATE_END', name] + fields[2:])

    def test_join(self):
        rows = ['CLOUD_REMAINING100_PASS fixture', 'KNOT_BEGIN', *self.state('KNOT', False)]
        tail = ['NEXT_BEGIN', *self.support, *self.state('AFTER_SETS'),
                *registered(self.prior + ext.SUPPORT, self.units[4:]), *self.state('NEXT')]
        with tempfile.TemporaryDirectory() as d:
            prior, actual = Path(d) / 'prior', Path(d) / 'current'
            prior.write_text('\n'.join(rows) + '\n')
            with prior.open('rb') as f:
                prefix = ext.s2.prefix_digest(f)

            def audit(lines):
                actual.write_text('\n'.join(lines) + '\n')
                return ext.audit_run(actual, prior, self.prior, [], self.units, prefix, self.plan)

            result = audit(rows + tail)
            self.assertEqual(result['registrations']['new_constants'], 0)
            self.assertEqual(result['finite_sets']['new_definitions'], 27)
            self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
            for changed in (rows + tail[:-1], rows + tail + ['NEXT_END'],
                            rows + ['NEXT_BEGIN'] + tail, rows + ['KNOT_END'] + tail):
                with self.assertRaises(ValueError):
                    audit(changed)

    def test_registry_and_position(self):
        check = ext.audit_support
        for changed in (self.support[1:], self.support + ['HSET_END'],
                        self.raw + list(registered(self.prior, ext.SUPPORT)),
                        self.support[:-2] + self.support[-2:][::-1]):
            with self.assertRaises(ValueError):
                check(changed, self.prior, self.before, self.after, self.plan['finite_sets'])

    def test_adjacent_snapshots(self):
        for before, after in [(self.before, self.before), (self.after, self.after)]:
            with self.assertRaisesRegex(ValueError, 'bootstrap disagree'):
                ext.audit_support(self.support, self.prior, before, after, self.plan['finite_sets'])

    def test_split_and_wrong_tag(self):
        records = list(self.state('AFTER_SETS'))
        with self.assertRaisesRegex(ValueError, 'snapshot'):
            ext.phase(records[:1] + ['NEXT_LOADING'] + records[1:], 'AFTER_SETS')
        with self.assertRaisesRegex(ValueError, 'unexpected final state'):
            ext.phase(records, 'NEXT')


if __name__ == '__main__':
    unittest.main()
