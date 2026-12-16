"""Negative controls for the fallback file and the shared overlay."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_joint_ranges as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF')
class RangesTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        cls.folder = Path(os.environ.get('X64_RANGES_SOURCE', check.meta.SOURCE.parent))
        cls.src = check.sources(cls.folder)
        cls.rows = check.inspect(cls.raw, *cls.src)

    def test_all_bytes(self):
        self.assertEqual(sum(len(row[2]) for row in self.rows), 453)
        for start, name, payload in self.rows:
            for i in range(len(payload)):
                with self.subTest(name=name, index=i), self.assertRaisesRegex(ValueError, 'bytes '):
                    altered = bytearray(self.raw)
                    altered[start+i] ^= 1
                    check.compare(altered, self.rows)

    def test_overlap(self):
        with self.assertRaisesRegex(ValueError, 'overlap'):
            check.compare(self.raw, self.rows[:18]+[(1494773, 'resume', b'\xeb\xc9')]+self.rows[18:])
        with self.assertRaisesRegex(ValueError, 'overlap'):
            check.compare(self.raw, self.rows[:8]+self.rows[7:])

    def test_source(self):
        for which, old, new, expected in (
            (0, 'regionSize : Z := 6253472382992', 'regionSize : Z := 6253472382993', 'bytes '),
            (0, 'resume := [B 235; B 201]', 'resume := [B 235; B 200]', 'bytes hintText'),
            (0, 'EndFile f /\\ FileAt f 1494583 backText /\\ FileAt f 1494496 readText',
             'EndFile f /\\ FileAt f 1494583 backText /\\ FileAt f 1494497 readText', 'FileRanges'),
            (0, 'clearAccept ++ restoreAccept ++ returnAccept',
             'clearAccept ++ returnAccept ++ restoreAccept', 'embedded RET'),
            (1, '(1494731,hintText)', '(1494730,hintText)', 'FileRanges'),
            (1, '(1494933,serialText)', '(1494775,selectText)', 'piece count'),
            (1, 'setupPieces ++ dispatchPieces', 'dispatchPieces ++ setupPieces', 'assembly'),
            (2, 'setupPieces ++ X64ELFRequestPieces.pieces',
             'mainPieces ++ X64ELFRequestPieces.pieces', 'combined assembly'),
        ):
            with self.subTest(fragment=old):
                self.assertIn(old, self.src[which])
                altered = list(self.src)
                altered[which] = altered[which].replace(old, new, 1)
                with self.assertRaisesRegex(ValueError, expected):
                    check.inspect(self.raw, *altered)

    @unittest.skipUnless(os.environ.get('X64_UPSTREAM'), 'set X64_UPSTREAM')
    def test_combined(self):
        result = check.check(self.raw, self.folder, Path(os.environ['X64_UPSTREAM']))
        self.assertEqual((result['requirements'], result['unique_slices']), (24, 23))
        self.assertEqual((result['merged_slices'], result['merged_bytes']), (363, 10885))
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])


if __name__ == '__main__':
    unittest.main()
