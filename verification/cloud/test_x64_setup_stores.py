"""Local encoding checks. No external tools, compiler or fixture downloads."""
import unittest

from emit_x64_setup_stores import extract
from inspect_x64_setup_stores import encoding


class TestStoreEncoding(unittest.TestCase):
    def group(self, offset, kind, value):
        family, instructions = encoding(offset, kind, value)
        code = b''.join(b for _, b in instructions)
        term, = extract(code)
        return family, code.hex(), term

    def test_first_store(self):
        family, raw, term = self.group(0, 'addr', 35433480192)
        self.assertEqual(family, 'addr64')
        self.assertEqual(raw, '48b800000040080000004c01c0498900')
        self.assertEqual(term, 'Group (Relative (Lit64 (B 0) (B 0) (B 0) (B 64) '
                         '(B 8) (B 0) (B 0) (B 0))) Disp0')

    def test_displacement_and_signed_immediate_boundaries(self):
        family, raw, term = self.group(120, 'imm', 2**31 - 1)
        self.assertEqual(family, 'imm32')
        self.assertEqual(raw, '48c7c0ffffff7f49894078')
        self.assertIn('Disp8 (B 120)', term)
        family, raw, term = self.group(128, 'imm', 2**31)
        self.assertEqual(family, 'imm64')
        self.assertEqual(raw, '48b8000000800000000049898080000000')
        self.assertIn('Disp32 (B 128) (B 0) (B 0) (B 0)', term)
        self.assertEqual(self.group(1472, 'addr', 43072)[0], 'addr32')

    def test_four_registers(self):
        for reg, name, offset, raw in (
            ('rdi', 'SrcDI', 16, '49897810'), ('rdx', 'SrcDX', 24, '49895018'),
            ('rsi', 'SrcSI', 1480, '4989b0c8050000'), ('rcx', 'SrcCX', 1488, '498988d0050000')):
            _, encoded, term = self.group(offset, 'reg', reg)
            self.assertEqual(encoded, raw)
            self.assertIn('Direct ' + name, term)

    def test_reject_wrong_base_source_or_truncation(self):
        for raw in ('49897910', '4989f8', '498900', '498950', '4989b0c80500',
                    '48c7c000000000498910', '48b80000', '49897810ff'):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                list(extract(bytes.fromhex(raw)))


if __name__ == '__main__':
    unittest.main()
