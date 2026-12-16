"""Check the staged equality tactics against all six candidate files of trial G."""
import gzip
import hashlib
import json
from pathlib import Path
import tarfile
import unittest

import hol_knot_extension as ext
import hol_ordered_comparison_tactics as tactics
from test_hol_knot_next_types import select

HERE = Path(__file__).resolve().parent
FOCUS = HERE / 'evidence/hol-batched-focus-v1'


class OrderedComparisons(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = select(128, 133)
        cls.rows = cls.plan['ordered_sources']
        cls.files = {r['unit'].lower() + '.ml': ext.stage_source(r) for r in cls.rows}
        ext.wildcards.stage(cls.plan, cls.files)

    def test_original_and_staged(self):
        self.assertEqual(set(tactics.TACTICS), {r['unit'] for r in self.rows})
        self.assertEqual(len(self.plan['expected_exact_exports']), 40)
        self.assertEqual(len(self.plan['expected_exact_declaration_bindings']), 26)
        self.assertEqual(sum(len(edits) for _, edits in tactics.TACTICS.values()), 29)
        path = Path(tactics.__file__).resolve()
        self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), ext.PINS[path])

    def test_exact_passing_files(self):
        archive = FOCUS / 'trial-joint-g.tar.gz'
        self.assertEqual(hashlib.sha256(archive.read_bytes()).hexdigest(),
                         archive.with_suffix('.gz.sha256').read_text().split()[0])
        with tarfile.open(archive, 'r:gz') as data:
            review = json.loads((FOCUS / 'review-joint-g.json').read_bytes())['trials']['joint-g']
            self.assertEqual((review['status'], review['completed'], review['last']),
                             ('command_passed_not_proof_accepted', 687, 'B113_END'))
            trial = json.load(data.extractfile('hol-speed-next/' + review['build'] + '/trial.json'))
            self.assertEqual(set(trial['candidate_inputs']), set(tactics.TACTICS))
            for unit, sha in trial['candidate_inputs'].items():
                key = unit.lower() + '.ml'
                self.assertEqual(hashlib.sha256(self.files[key]).hexdigest(), sha)
                copies = [e for e in data.getmembers() if e.isfile() and
                          Path(e.name).name == key and not e.name.startswith('hol-speed-next/')]
                self.assertEqual(len(copies), 1)
                self.assertEqual(data.extractfile(copies[0]).read(), self.files[key])

    def test_original_lexer_and_observer(self):
        # One local eta tactic stopped repeating an old pattern match.
        # Its defining equation still needs exactly one wildcard repair.
        module = next(r for r in self.rows if r['order'] == 132)
        self.assertEqual(len(module['source']['wildcard_insertions']), 1)
        old = gzip.decompress((FOCUS / 'hol_knot_wildcards.py.gz').read_bytes())
        self.assertEqual(hashlib.sha256(old).hexdigest(),
                         '7b434b20ac12111dcdc2ee1e712645bf10a7730d25b02b8443c20b29489074ac')
        with self.assertRaisesRegex(ValueError, 'wrong wildcard count'):
            ext.wildcards.separate(self.files[module['unit'].lower() + '.ml'], 132)


if __name__ == '__main__':
    unittest.main()
