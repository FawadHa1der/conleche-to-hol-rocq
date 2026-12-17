"""Source-only checks for rows 138–156 and the two retained HOL diagnostics."""
import copy
import hashlib
import json
import re
from pathlib import Path
import tarfile
import unittest
from unittest import mock

import hol_knot_extension as ext
import hol_knot_sources as sources
import hol_walk_field_tactics as tactics
from test_hol_knot_next_types import select


EVIDENCE = ext.CLOUD / 'evidence'
WALK = EVIDENCE / 'hol-walk-focus-v1'
FIELDS = EVIDENCE / 'hol-fields-focus-v1'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def bodies(data):
    """Separate tactic bodies from byte-exact source, including local helpers."""
    fixed, result, start = [], {}, 0
    for match in sources.QUOTED.finditer(data.decode('ascii')):
        if match[2].startswith('prove'):
            begin = match.end() + 1
            end = data.index(b';;', begin)
            if match[1] in result or data[begin-1:begin] != b',' or data[end-1:end] != b')':
                raise ValueError('unexpected proof boundary ' + match[1])
            fixed.append(data[start:begin])
            result[match[1]] = data[begin:end]
            start = end
    fixed.append(data[start:])
    return fixed, result


def after_knot_specialization(case, row, archived):
    """The retained diagnostics predate the correction in untested proof bodies."""
    old = b'SPEC `fuel:num` (MATCH_MP SOURCE_ACTUAL_CACHED_KNOT_SIMULATION'
    new = b'SPECL [`fuel:num`;`mode:source_mode`] (MATCH_MP SOURCE_ACTUAL_CACHED_KNOT_SIMULATION'
    case.assertEqual(archived.count(old), {145: 2, 146: 1}.get(row, 0))
    case.assertNotIn(new, archived)
    changed = archived.replace(old, new)
    case.assertEqual(changed.replace(new, old), archived)
    if row == 153:
        # In the first THENL branch, keep all tactics after CONJ_TAC
        # together so that the nested THENL gets its own two goals.
        case.assertEqual(digest(changed), 'a974265cf1bf7d6563af780e38db4cf7768c016b9f7d5c4f75f032444327f0ae')
        for before, after in (
                (b'CONJ_TAC THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN', b'CONJ_TAC THEN (X_GEN_TAC `a:V` THEN DISCH_TAC THEN'),
                (b'ASM_SIMP_TAC[SOURCE_TRUTH_ISTY; ST_MEM_TRUTHVAL] THEN EXISTS_TAC `a:V` THEN ASM_REWRITE_TAC[];', b'ASM_SIMP_TAC[SOURCE_TRUTH_ISTY; ST_MEM_TRUTHVAL] THEN EXISTS_TAC `a:V` THEN ASM_REWRITE_TAC[]);')):
            case.assertEqual(changed.count(before), 1)
            case.assertNotIn(after, changed)
            changed = changed.replace(before, after)
    return changed


class WalkField(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = select(138, 156)
        cls.rows = {r['order']: r for r in cls.plan['ordered_sources']}
        cls.original = {r['unit']: sources.local(r['source']['path']).read_bytes()
                        for r in cls.rows.values()}
        cls.before = {r['unit']: ext.stage_source(r) for r in cls.rows.values()}
        cls.files = {unit.lower() + '.ml': data for unit, data in cls.before.items()}
        ext.wildcards.stage(cls.plan, cls.files)

    def test_knot_match_specializations(self):
        """Check the exact premise and mode specialization at all four structural uses."""
        # In the pinned HOL kernel library, MATCH_MP re-generalizes the
        # outer quantified variables not free in its premise, in order.
        core = sources.ROOT.parent / '.proof-native/hol-linux-core-build-v3/hol_fast_inlined.ml'
        if core.is_file():
            code = sources.read(core, 'e35a0b8515039c5ad3787abf4f1c2a4998ddb2ecefd8614acd4c454ecdf6710e', {})
            match = code.split(b'let MATCH_MP ith =', 1)[1].split(b';;', 1)[0]
            self.assertIn(b'let svs,pvs = partition (C vfree_in ant) avs', match)
            self.assertIn(b'GENL svs (DISCH ant (GENL pvs (UNDISCH th1)))', match)

        def quote(data, name):
            statement, = (m[3] for m in sources.QUOTED.finditer(data.decode('ascii')) if m[1] == name)
            return ' '.join(statement.split())

        key = 'SOURCE_ACTUAL_CACHED_KNOT_SIMULATION'
        knot = ext.stage_source(select(137, 137)['ordered_sources'][0])
        self.assertEqual(digest(knot), '53b451419c63397d2fbdc6bcf494b0067dc7ea52ea6e5278c45cfed7d775b6ea')
        binders, body = quote(knot, key).split('.', 1)
        premise, conclusion = body.strip().split(' ==> ')
        self.assertEqual(binders, '!fuel mode env fe')
        self.assertEqual(premise.count('/\\'), 5)
        # The premise contains two local name/field binders, disjoint
        # from the four outer variables. No general HOL parser is needed.
        free = set(re.findall(sources.IDENT, premise))
        self.assertEqual([v for v in binders[1:].split() if v not in free], ['fuel', 'mode'])
        self.assertEqual(conclusion, 'source_cachedCallsSim mode env(source_actualCachedKnot fuel mode fe)'
                                     '(source_pureKnot mode)')
        receivers = {
            145: ('call_composition', 'INFER', '8e7100f174234d1891343ffd0d95f5192f6bab4db49dcfb1c9deb24f04a2edb9'),
            146: ('bulk_leaf_simulation', 'WHNF', 'a4ae0098812e277283e51d17bb9e69ef855aa8f96b48a98a7b0f232683d90d1e'),
            152: ('comparison_lists', 'DEFEQ', 'bef4bdf339b683dd25e552b6b34ca2208497daa3270baed858519a45b7fc2f86'),
        }
        seen = []
        for i, (module, operation, pin) in receivers.items():
            rule = 'SOURCE_CACHED_' + operation + '_RUN_LOCAL'
            provider = sources.read(sources.ROOT / ('hol-light/source_cached_' + module + '.ml'), pin, {})
            first = quote(provider, rule).split('. ', 1)[1].split(' /\\ ', 1)[0]
            self.assertEqual(first, 'source_cachedCallsSim mode env r(source_pureKnot mode)')
            self.assertEqual(first.replace(' r(', '(source_actualCachedKnot fuel mode fe)('), conclusion)
            staged = self.files[self.rows[i]['unit'].lower() + '.ml']
            for j, (name, tactic) in enumerate(bodies(staged)[1].items(), 1):
                if key.encode() not in tactic:
                    continue
                seen.append((i, j))
                self.assertTrue(quote(staged, name).split('. ', 1)[1].startswith(premise + ' /\\ '))
                compact = ' '.join(tactic.decode('ascii').split())
                self.assertEqual(compact.count(key), 1)
                self.assertIn('SPECL [`fuel:num`;`mode:source_mode`] (MATCH_MP ' + key, compact)
                self.assertIn('[f 0;f 1;f 2;f 3;f 4;f 5]', compact)
                self.assertIn('MATCH_MP ' + rule, compact)
        self.assertEqual(seen, [(145, 3), (145, 4), (146, 4), (152, 6)])

    def test_reversible_proof_bodies(self):
        self.assertEqual(len(self.plan['expected_exact_exports']), 98)
        self.assertEqual(len(self.plan['expected_exact_declaration_bindings']), 46)
        self.assertEqual(len(self.plan['expected_type_bindings']), 2)
        self.assertEqual(set(tactics.TACTICS), set(self.original) - {'Source_axiom_readings'})
        self.assertEqual(sum(len(v[1]) for v in tactics.TACTICS.values()), 75)
        path = Path(tactics.__file__).resolve()
        self.assertEqual(digest(path.read_bytes()), ext.PINS[path])
        for unit, original in self.original.items():
            with self.subTest(unit=unit):
                staged = self.before[unit]
                if unit == 'Source_axiom_readings':
                    self.assertEqual(staged, original)
                    continue
                pin, edits = tactics.TACTICS[unit]
                self.assertEqual(digest(staged), pin)
                fixed, old = bodies(original)
                revised_fixed, new = bodies(staged)
                self.assertEqual(revised_fixed, fixed)
                self.assertEqual(list(new), list(old))
                self.assertEqual(edits, [(new[k], v) for k, v in old.items() if new[k] != v])
                for revised, archived in reversed(edits):
                    self.assertEqual(staged.count(revised), 1)
                    staged = staged.replace(revised, archived)
                self.assertEqual(staged, original)

    def test_separate_lexer_pass(self):
        for order, row in self.rows.items():
            unit, src = row['unit'], row['source']
            before, staged = self.before[unit], self.files[unit.lower() + '.ml']
            if order == 147:
                self.assertEqual(src['tactic_sha256'], digest(before))
                self.assertEqual(src['staged_sha256'], digest(staged))
                self.assertEqual(before.count(b'.~'), 1)
                self.assertEqual(before.replace(b'.~', b'. ~'), staged)
                self.assertEqual(ext.wildcards.restore_dot(staged, src['dot_insertion']), before)
            else:
                self.assertEqual(staged, before)
        changed = [b for key in ('expected_exact_exports', 'expected_exact_declaration_bindings')
                   for b in self.plan[key] if 'historical_quotation' in b]
        self.assertEqual([b['name'] for b in changed], [ext.wildcards.DOT_NEGATIONS[147]])
        self.assertEqual(changed[0]['quotation'], changed[0]['historical_quotation'].replace('.~', '. ~'))

    def open_checked(self, path):
        pin = path.with_suffix('.gz.sha256').read_text().split()[0]
        self.assertEqual(digest(path.read_bytes()), pin)
        archive = tarfile.open(path, 'r:gz')
        self.addCleanup(archive.close)
        return archive

    def check_trial(self, folder, label, root, selected, count):
        review = json.loads((folder / f'review-{label}.json').read_bytes())['trials'][label]
        self.assertEqual((review['status'], review['completed'], review['last']),
                         ('command_passed_not_proof_accepted', count, 'B113_END'))
        self.assertEqual(review['blocked'] + review['failed'], [])
        self.assertEqual(review['proven'], [f'{i}_{j}' for i, j in selected])
        archive = self.open_checked(folder / f'trial-{label}.tar.gz')
        trial = json.load(archive.extractfile(f"{root}/{review['build']}/trial.json"))
        self.assertIs(trial['proof_acceptance'], False)
        self.assertIs(trial['full_port_complete'], False)
        names = {i: [b['name'] for b in self.plan['expected_exact_exports']
                     if b['unit'] == self.rows[i]['unit']] for i, _ in selected}
        self.assertEqual(trial['targets'], [names[i][j-1] for i, j in selected])
        units = {self.rows[i]['unit'] for i, _ in selected}
        self.assertEqual(set(trial['inputs']), units)
        self.assertEqual(set(trial['candidate_inputs']), units)
        for unit in units:
            key = unit.lower() + '.ml'
            original = self.original[unit]
            if unit == self.rows[147]['unit']:
                original = original.replace(b'.~', b'. ~')
            self.assertEqual(digest(original), trial['inputs'][unit])
            copies = [m for m in archive.getmembers() if m.isfile()
                      and Path(m.name).name == key and not m.name.startswith(root + '/')]
            self.assertEqual(len(copies), 1)
            data = archive.extractfile(copies[0]).read()
            self.assertEqual(digest(data), trial['candidate_inputs'][unit])
            row = next(i for i, _ in selected if self.rows[i]['unit'] == unit)
            revised = after_knot_specialization(self, row, data)
            self.assertEqual(revised, self.files[key])
            before, after = bodies(data)[1], bodies(revised)[1]
            for i, j in selected:
                if i == row:
                    name = list(before)[j - 1]
                    self.assertEqual(before[name], after[name])

    def test_walk_b(self):
        selected = [(i, j) for i, n in enumerate((8, 4, 4, 2, 5, 8, 6), 138)
                    for j in range(1, n + 1)]
        self.check_trial(WALK, 'walk-b', 'hol-later-after-eq', selected, 519)

    def test_fields_c(self):
        selected = [(146, 1), (147, 1), (147, 2), (147, 6), (148, 1),
                    (149, 1), (149, 2), (149, 3), (149, 4),
                    (152, 1), (152, 2), (152, 3), (152, 5), (152, 7)]
        self.check_trial(FIELDS, 'fields-c', 'hol-fields-next', selected, 608)

    def test_unselected_drafts(self):
        # These six files have no selected proof in either diagnostic.
        archive = self.open_checked(FIELDS / 'drafts.tar.gz')
        for i in (145, 150, 151, 153, 155, 156):
            key = self.rows[i]['unit'].lower() + '.ml'
            root = 'hol-walk-145' if i < 151 else 'hol-guard-151'
            data = archive.extractfile(root + '/' + key).read()
            self.assertEqual(self.files[key], after_knot_specialization(self, i, data))

    def test_choice_grouping(self):
        unit = self.rows[153]['unit']
        before = self.before[unit]
        _, proofs = bodies(before)
        tactic = proofs['SOURCE_NONEMPTY_INHABITED']
        self.assertIn(b'CONJ_TAC THEN (X_GEN_TAC `a:V` THEN DISCH_TAC THEN', tactic)
        self.assertIn(b'EXISTS_TAC `a:V` THEN ASM_REWRITE_TAC[]);', tactic)
        self.assertEqual(before, self.files[unit.lower() + '.ml'])

    def test_choice_trial_receipts(self):
        archive_path = EVIDENCE / 'hol-choice-focus-v1' / 'trials.tar.gz'
        self.assertEqual(digest(archive_path.read_bytes()),
                         'a1bedefb10455233bc17f08d9b3fb48e7b1d18b8afe08b080a48d1913566bf17')
        with tarfile.open(archive_path, 'r:gz') as archive:
            for trial, repaired in [('choiceA', True), ('choiceB', False)]:
                with self.subTest(trial=trial):
                    result = json.load(archive.extractfile(trial + '/focus-result.json'))
                    self.assertIs(result['repair'], repaired)
                    self.assertIs(result['eligible_for_registration'], False)
                    self.assertIs(result['proof_acceptance'], False)
                    self.assertIs(result['full_port_complete'], False)
                    self.assertEqual([c['label'] for c in result['commands']], ['compile_link', 'focus'])
                    for command in result['commands']:
                        path = trial + '/evidence/' + Path(command['attempt']).name + '/'
                        raw = archive.extractfile(path + 'receipt.json').read()
                        self.assertEqual(digest(raw), command['receipt_sha256'])
                        receipt = json.loads(raw)
                        self.assertEqual(receipt['status'], 'command_passed_not_proof_accepted')
                        log = archive.extractfile(path + 'command.log').read()
                        self.assertEqual(digest(log), receipt['evidence_files']['command.log'])
                    lines = log.splitlines()
                    self.assertEqual(lines.count(b'CHOICE_DONE'), 1)
                    self.assertEqual(lines.count(b'CHOICE_THENL goals=4 branches=2'), 0 if repaired else 1)
                    self.assertEqual(lines.count(b'CHOICE_THENL goals=2 branches=2'), 7 if repaired else 3)
                    states = ['ok'] * 3 if repaired else ['ok', 'failed', 'blocked']
                    self.assertEqual(result['observations']['states'],
                                     {f'153.{i}': s for i, s in enumerate(states, 1)})
                    self.assertEqual([line for line in lines if line.startswith(b'CHOICE_CHECK ')],
                                     [f'CHOICE_CHECK 153.{i}'.encode() for i, s in enumerate(states, 1)
                                      if s == 'ok'])
                    self.assertEqual([line for line in lines if line.startswith(b'TAIL_FAIL ')],
                                     [] if repaired else [b'TAIL_FAIL 153.2 "seqapply: Length mismatch"'])

    def test_reject_early_lexer_edit(self):
        row = copy.deepcopy(self.rows[147])
        unit = row['unit']
        before = self.before[unit]
        bad = before.replace(b'.~', b'. ~')
        edits = tactics.TACTICS[unit][1] + [(b'. ~', b'.~')]
        with mock.patch.dict(ext.STAGED_TACTICS, {unit: (digest(bad), edits)}):
            with self.assertRaisesRegex(ValueError, 'tactic changed a quoted statement'):
                ext.stage_source(row)


if __name__ == '__main__':
    unittest.main()
