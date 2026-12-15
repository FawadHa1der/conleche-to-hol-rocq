"""Exercise the ELF comparisons after authentication, including interior corruptions."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_call as call


def modified(raw, offset):
    result = bytearray(raw)
    result[offset] ^= 1
    return bytes(result)


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the validated binary')
class MainCallTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(os.environ.get('CON_AGUA', '/workspace/upstream-con-agua'))
        cls.binary = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        source = call.meta.SOURCE.with_name('X64ELFMainCall.v')
        cls.source = Path(os.environ.get('X64_MAIN_CALL_SOURCE', source)).read_text(encoding='ascii')
        cls.data = (root / 'pins.bin').read_bytes()
        cls.rows = call.read_pinned(root, call.REASONS)
        cls.main = (root / 'main.c').read_bytes()
        cls.loads = call.meta.check_header(call.meta.extract(cls.binary)['header'])

    def read(self, binary=None, source=None):
        return call.inspect(binary or self.binary, self.loads, self.data, self.rows, self.main,
                            source or self.source)

    def test_image(self):
        result = self.read()
        self.assertEqual(result['reason_entries'], 160)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_pin_data(self):
        for i in (0, 720954, 1441907):
            with self.subTest(i=i), self.assertRaisesRegex(ValueError, 'embedded pin bytes'):
                self.read(modified(self.binary, 12400+i))

    def test_caller(self):
        for va in (0x16defc, 0x16df04, 0x16df0e, 0x16dfaa, 0x16dfc1, 0x16e2a3, 0x16e2fc):
            with self.subTest(va=va), self.assertRaises(ValueError):
                self.read(modified(self.binary, va-4096))

    def test_call(self):
        for i in range(5):
            with self.subTest(i=i), self.assertRaises(ValueError):
                self.read(modified(self.binary, 1494948+i))
        for old, new in [('B 141', 'B 140'), ('1499049', '1499048'), ('1675062', '1675063')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.read(source=self.source.replace(old, new))

    def test_reason_text(self):
        for pos in (0x1630e4+4, 3103, 3103+len('an input of … bytes or more'.encode())):
            with self.subTest(pos=pos), self.assertRaisesRegex(ValueError, 'reason'):
                self.read(modified(self.binary, pos))


if __name__ == '__main__':
    unittest.main()
