"""Small negative controls for the cancellation replay, using only archived data."""
import json
import lzma
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay


class ReplayControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.parent = replay.reach.archive('reach', replay.reach.PIN)
        replay.require(replay.digest(replay.ARCHIVE) == replay.PIN, 'Cancel archive digest')
        cls.data = json.loads(lzma.decompress(replay.ARCHIVE.read_bytes()))

    def test_record(self):
        self.assertEqual({p.stem for p in replay.HERE.glob('*.v')}, set(replay.ORDER))
        replay.check(self.data, self.parent)

    def test_incomplete_or_inconsistent(self):
        dest = 'Cancel/Public.v'
        def replace_entry(key, value):
            return {key: {**self.data[key], dest: value}}

        def replace_kernel(old, new=''):
            self.assertEqual(self.data['kernel'].count(old), 1)
            return {'kernel': self.data['kernel'].replace(old, new)}

        cases = [
            ('proof_acceptance', {'proof_acceptance': True}),
            ('full_port_complete', {'full_port_complete': True}),
            ('compiler output', replace_entry('logs', '')),
            ('sources', replace_entry('sources', '0' * 64)),
            ('queries', replace_entry('queries', self.data['queries'][dest][:-1])),
            ('kernel completion', replace_kernel('Modules were successfully checked')),
            ('Axioms', replace_kernel('* Axioms: <none>', '* Axioms: sample')),
            ('Cancel constants', replace_kernel('  checking cst:Cancel.Public.no_environment_test\n')),
        ]
        for label, changes in cases:
            with self.subTest(label=label), self.assertRaisesRegex(ValueError, '^' + label + '$'):
                replay.check({**self.data, **changes}, self.parent)


if __name__ == '__main__':
    unittest.main()
