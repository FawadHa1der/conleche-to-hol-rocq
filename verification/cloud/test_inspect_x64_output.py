"""Mutation checks enter the static comparator after authentication."""
import os
from pathlib import Path
import unittest

import inspect_x64_output as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the authenticated image')
class OutputTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        cls.loads = check.meta.check_header(check.meta.extract(cls.raw)['header'])
        source = check.meta.SOURCE.with_name('X64OutputBytes.v')
        cls.source = Path(os.environ.get('X64_OUTPUT_SOURCE',source)).read_text(encoding='ascii')
        root = Path(os.environ.get('CON_AGUA','/workspace/upstream-con-agua'))
        cls.reasons = check.read_pinned(root, check.REASONS)

    def inspect(self, raw=None, source=None):
        return check.inspect(raw or self.raw, self.loads, source or self.source, self.reasons)

    def mutate(self, pos):
        raw = bytearray(self.raw)
        raw[pos] ^= 1
        with self.subTest(pos=pos), self.assertRaises(ValueError):
            self.inspect(raw)

    def test_calls(self):
        result = self.inspect()
        self.assertEqual(result['post_je_bytes'], 207)
        self.assertEqual(result['reason_count'], 160)
        self.assertEqual(len(result['output_calls']), 6)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_instructions(self):
        for pos in range(1495731,1495731+207):
            self.mutate(pos)

    def test_strings(self):
        for addr, msg in check.FORMATS.items():
            self.mutate(addr + len(msg))
        for row in (1,80,159):
            self.mutate(1454308 + 4*row)

    def test_linkage(self):
        for addr in check.TARGETS:
            self.mutate(addr - 4096 + 2)
        for i in (17,29):
            self.mutate(0x2e8 + 24*i)
        for row in (14,25):
            self.mutate(0x898 + 24*row + 8)

    def test_slices(self):
        for old,new in [('1499827','1499828'),('B 254','B 253'),
                        ('branchTagged ++','branchResource ++'),('B 142','B 141')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.inspect(source=self.source.replace(old,new))


if __name__ == '__main__':
    unittest.main()
