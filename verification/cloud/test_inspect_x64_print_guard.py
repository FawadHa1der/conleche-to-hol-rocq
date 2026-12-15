"""Corrupt the comparison inputs after authenticating the real ELF."""
import os
from pathlib import Path
import unittest

import inspect_x64_print_guard as guard


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the validated binary')
class PrintGuardTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.binary = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        source = guard.meta.SOURCE.with_name('X64PrintGuard.v')
        cls.source = Path(os.environ.get('X64_PRINT_GUARD_SOURCE', source)).read_text(encoding='ascii')
        cls.loads = guard.meta.check_header(guard.meta.extract(cls.binary)['header'])

    def test_image(self):
        result = guard.inspect(self.binary, self.loads, self.source)
        self.assertEqual(result['accept_pc'], 1499863)
        self.assertEqual(result['other_pc'], 1499827)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_mutations(self):
        for i in range(19):
            raw = bytearray(self.binary)
            raw[1495712 + i] ^= 1
            with self.subTest(i=i), self.assertRaisesRegex(ValueError, 'guard instructions'):
                guard.inspect(raw, self.loads, self.source)

    def test_sources(self):
        for old, new in [('B 184', 'B 185'), ('1499863', '1499864'), ('1499827', '1499828'),
                         ('xorFirst ++ orSecond', 'orSecond ++ xorFirst'), ('71757147230292', '42')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                guard.inspect(self.binary, self.loads, self.source.replace(old, new))


if __name__ == '__main__':
    unittest.main()
