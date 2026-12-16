"""Check the staged equality tactics against the proven portion of trial D."""
from unittest import mock
import hashlib
import json
from pathlib import Path
import tarfile
import unittest

import hol_knot_extension as ext
import hol_equality_knot_tactics as tactics
from test_hol_knot_next_types import select

HERE = Path(__file__).resolve().parent
FOCUS = HERE / 'evidence/hol-equality-focus-v1'


class EqualityKnot(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = select(134, 137)
        cls.rows = cls.plan['ordered_sources']
        cls.files = {r['unit'].lower() + '.ml': ext.stage_source(r) for r in cls.rows}
        ext.wildcards.stage(cls.plan, cls.files)

    def test_original_and_staged(self):
        self.assertEqual(set(tactics.TACTICS), {r['unit'] for r in self.rows})
        self.assertEqual(len(self.plan['expected_exact_exports']), 23)
        self.assertEqual(len(self.plan['expected_exact_declaration_bindings']), 13)
        self.assertEqual(sum(len(edits) for _, edits in tactics.TACTICS.values()), 20)
        path = Path(tactics.__file__).resolve()
        self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), ext.PINS[path])

    def test_exact_passing_files(self):
        archive = FOCUS / 'trial-eq-d.tar.gz'
        self.assertEqual(hashlib.sha256(archive.read_bytes()).hexdigest(),
                         archive.with_suffix('.gz.sha256').read_text().split()[0])
        with tarfile.open(archive, 'r:gz') as data:
            review = json.loads((FOCUS / 'review-eq-d.json').read_bytes())['trials']['eq-d']
            self.assertEqual((review['status'], review['completed'], review['last']),
                             ('command_passed_not_proof_accepted', 716, 'B113_END'))
            trial = json.load(data.extractfile('hol-eq-next/' + review['build'] + '/trial.json'))
            knot = 'Source_actual_cached_knot'
            self.assertEqual(set(trial['candidate_inputs']), set(tactics.TACTICS) - {knot})
            wanted = [f'{i}_{j}' for i, n in [(134, 10), (135, 2), (136, 4), (137, 1)]
                      for j in range(1, n + 1)]
            self.assertCountEqual(review['proven'], wanted)
            self.assertEqual(review['blocked'] + review['failed'], [])
            for unit, sha in trial['candidate_inputs'].items():
                key = unit.lower() + '.ml'
                copies = [e for e in data.getmembers() if e.isfile() and
                          Path(e.name).name == key and not e.name.startswith('hol-eq-next/')]
                self.assertEqual(len(copies), 1)
                passing = data.extractfile(copies[0]).read()
                self.assertEqual(hashlib.sha256(passing).hexdigest(), sha)
                current = self.files[key]
                if unit == 'Source_cached_equality_body':
                    # Trial D did not run the structural memo wrapper.
                    change = tactics.TACTICS[unit][1][-1]
                    self.assertEqual(current.count(change[0]), 1)
                    current = current.replace(*change)
                self.assertEqual(current, passing)

            # Only the second and subsequent proofs changed in row 137.
            staged = self.files[knot.lower() + '.ml']
            original = staged
            for pair in reversed(tactics.TACTICS[knot][1]):
                original = original.replace(*pair)
            self.assertEqual(hashlib.sha256(original).hexdigest(), trial['inputs'][knot])
            prefix = b'let SOURCE_CACHED_EAGER_MEMO_SIMULATION = prove'
            self.assertIn(prefix, original)
            self.assertEqual(staged.split(prefix)[0], original.split(prefix)[0])

    def test_reject_changed_anchors(self):
        row = select(137, 137)['ordered_sources'][0]
        name = row['unit']
        sha, edits = tactics.TACTICS[name]
        for i in (2, 3, 4):
            with self.subTest(i=i):
                new, old = edits[i]
                self.assertIn(b'`,', old)
                bad = edits.copy()
                bad[i] = new, old.split(b'`,', 1)[1]
                with mock.patch.dict(ext.STAGED_TACTICS, {name: (sha, bad)}):
                    with self.assertRaisesRegex(ValueError, 'unexpected historical tactic|wrong staged source'):
                        ext.stage_source(row)


if __name__ == '__main__':
    unittest.main()
