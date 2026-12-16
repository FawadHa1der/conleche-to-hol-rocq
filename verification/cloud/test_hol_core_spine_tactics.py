"""Compare the production staging of rows 123–126 to the archived core-E trial."""
from hashlib import sha256
import json
from pathlib import Path
import tarfile
import unittest
from unittest.mock import patch

import diagnose_hol_cache_native as diagnostic
import diagnose_hol_memo_lanes as lanes
import hol_core_option_tactics as options
import hol_core_spine_tactics as spine
import hol_knot_extension as ext
from test_hol_knot_next_types import select


def digest(data):
    return sha256(data).hexdigest()


def stage():
    plan = select(123, 126)
    files = {r['unit'].lower() + '.ml': ext.stage_source(r) for r in plan['ordered_sources']}
    ext.wildcards.stage(plan, files)
    return plan, files


class CoreSpine(unittest.TestCase):
    def test_candidates_and_compiled_proofs(self):
        plan, files = stage()
        # The input hashes of the focused trial predate all fourteen proof edits.
        # Include the older standalone option annotation in that comparison.
        with patch.dict(ext.STAGED_TACTICS, options.TACTICS, clear=True):
            prior, previous = stage()
        for field in ('expected_exact_exports', 'expected_exact_declaration_bindings', 'expected_type_bindings'):
            self.assertEqual(plan[field], prior[field])
        self.assertEqual(len(plan['expected_exact_exports']), 24)
        self.assertEqual(len(plan['expected_exact_declaration_bindings']), 8)
        self.assertEqual(set(spine.TACTICS), {r['unit'] for r in plan['ordered_sources']})
        self.assertEqual(ext.PINS[Path(spine.__file__).resolve()], digest(Path(spine.__file__).read_bytes()))
        archive = ext.CLOUD / 'evidence/hol-core-focus-v1/trial-core-e.tar.gz'
        self.assertEqual(digest(archive.read_bytes()),
                         '8ff921a2451a7888fa0264ef47a64432c8893563987713e33497d1b85e0d3ce8')
        build = 'hol-123-next/tmpjjg62pum'
        with tarfile.open(archive) as trials:
            inputs = {}

            def read_input(path):
                data = trials.extractfile(path).read()
                inputs[path] = digest(data)
                return data.decode()

            trial = json.loads(read_input(build + '/trial.json'))
            self.assertFalse(trial['full_port_complete'] or trial['proof_acceptance'])
            self.assertTrue(trial['trace'] and trial['independent'])
            self.assertEqual(trial['case'], 'all')
            self.assertEqual(trial['targets'], [r['name'] for r in plan['expected_exact_exports']])
            self.assertEqual((len(trial['events']), trial['prerequisite_proofs']), (701, 224))
            selected, revised = [], []
            for row in plan['ordered_sources']:
                unit = row['unit']
                name = unit.lower() + '.ml'
                self.assertEqual(trial['inputs'][unit], digest(previous[name]))
                candidate = read_input('hol-123-e/candidates/' + name)
                generated = read_input(build + '/' + name)
                self.assertEqual(files[name], candidate.encode())
                source = previous[name].decode()
                self.assertEqual(diagnostic.proof_blind(candidate), diagnostic.proof_blind(source))
                old = {m[1]: source[m.start():source.index(';;', m.end())]
                       for m in ext.knot.sources.QUOTED.finditer(source)}
                for m in ext.knot.sources.QUOTED.finditer(candidate):
                    line = candidate.count('\n', 0, m.start()) + 1
                    tag = f'{unit}:{line}:{m[1]}'
                    selected.append(tag)
                    body = candidate[m.start():candidate.index(';;', m.end())]
                    if m[2].startswith('prove'):
                        if old[m[1]] != body:
                            revised.append(m[1])
                        # E wraps MESON tactics in a transparent tracing function.
                        traced = lanes.instrument(body, name, line)
                        check = f' in\n       let () = chained_check "{tag}" `{m[3]}` {m[1]} in'
                        self.assertEqual(generated.count(traced + check), 1, tag)
                    else:
                        self.assertEqual(old[m[1]], body)
                        self.assertEqual(generated.count(body + ';;'), 1, tag)
            self.assertEqual(len(revised), 14)
            self.assertEqual(trial['replacements'], revised)
            self.assertEqual(len(selected), 32)
            self.assertEqual(trial['events'][-len(selected):], selected)
            receipts = sorted(p for p in trials.getnames() if p.startswith(build + '/evidence/')
                              and p.endswith('/receipt.json'))
            self.assertEqual(len(receipts), 2)
            previous_inputs = None
            for path in receipts:
                record = json.load(trials.extractfile(path))
                self.assertEqual(record['status'], 'command_passed_not_proof_accepted')
                self.assertEqual(record['exit_code'], 0)
                self.assertFalse(record['proof_acceptance'] or record['full_port_complete'])
                for rel, expected in inputs.items():
                    self.assertEqual([v for k, v in record['inputs'].items() if k.endswith('/' + rel)], [expected])
                if previous_inputs is not None:
                    self.assertEqual(record['inputs'], previous_inputs)
                else:
                    self.assertEqual(record['command'][-6:-2], list(files))
                self.assertEqual(set(record['expected_outputs']), set(record['outputs']))
                previous_inputs = record['inputs'] | record['outputs']
                log = trials.extractfile(path.replace('receipt.json', 'command.log')).read()
                self.assertEqual(digest(log), record['evidence_files']['command.log'])
            observed = [s for s in log.decode(errors='replace').splitlines() if s.startswith('B113_')]
            expected = ['B113_' + op + ' ' + tag for tag in trial['events'] for op in ('TRY', 'OK')]
            self.assertEqual(observed, expected + ['B113_END'])

    def test_missing_edit_or_repinned_quote(self):
        for row in select(123, 126)['ordered_sources']:
            unit = row['unit']
            pin, edits = ext.STAGED_TACTICS[unit]
            for i in range(len(edits)):
                with self.subTest(unit=unit, edit=i):
                    shorter = edits[:i] + edits[i+1:]
                    with patch.dict(ext.STAGED_TACTICS, {unit: (pin, shorter)}):
                        with self.assertRaisesRegex(ValueError, 'wrong staged source|unexpected historical tactic'):
                            ext.stage_source(row)
            staged = ext.stage_source(row)
            forms = list(ext.knot.sources.QUOTED.finditer(staged.decode()))
            for proof in (False, True):
                for m in forms:
                    if m[2].startswith('prove') != proof:
                        continue
                    # Even a pinned new digest may not introduce a changed
                    # theorem or defining equation through a tactic entry.
                    original = m[0].encode()
                    altered = original[:-1] + b' F`'
                    self.assertEqual(staged.count(original), 1)
                    new_pin = digest(staged.replace(original, altered))
                    with patch.dict(ext.STAGED_TACTICS, {unit: (new_pin, edits + [(altered, original)])}):
                        with self.assertRaisesRegex(ValueError, 'quoted statement'):
                            ext.stage_source(row)
                    break


if __name__ == '__main__':
    unittest.main()
