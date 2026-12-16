"""Check changes to MAP_FAILED, close arguments, target and return address."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_map_return as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class MapReturnTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('wrong image')
        cls.ins = check.instructions(path)
        folder = Path(os.environ.get('X64_MAP_SOURCE', check.meta.SOURCE.parent))
        cls.src = (folder / check.FILE).read_text(encoding='ascii')

    def test_original(self):
        out = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((out['rva'], out['code_bytes'], out['instructions']), (1498470, 16, 5))
        self.assertEqual(out['close_return'], out['rva']+out['code_bytes'])
        self.assertFalse(out['proof_acceptance'])
        self.assertFalse(out['full_port_complete'])

    def test_map_failed(self):
        cmp = self.ins[1498470][0]
        self.assertEqual(cmp[:3], b'\x48\x83\xf8')
        imm = int.from_bytes(cmp[3:], 'little', signed=True) % (1 << 64)
        for ptr in (0, 1, 0xffffffff, 1 << 63, (1 << 64)-2, (1 << 64)-1):
            self.assertEqual((ptr - imm) % (1 << 64) == 0, ptr == (1 << 64)-1)

    def alter(self, pos, error):
        data = bytearray(self.raw)
        data[pos] ^= 1
        with self.subTest(offset=pos), self.assertRaisesRegex(ValueError, error):
            check.inspect(data, self.ins, self.src)

    def test_code(self):
        for start, length, error in [(1498442, 2, 'fallback'), (1498465, 5, 'mmap call'),
                                     (1498470, 16, 'instruction bytes'), (1498486, 7, 'return PC'),
                                     (1498493, 5, 'region jump'), (1498498, 3, 'fallback'),
                                     (2633360, 6, 'close GOT')]:
            for pos in range(start, start+length):
                self.alter(pos-4096, error)

    def test_import(self):
        self.alter(0x7c0+216+24*8+12, 'JUMP_SLOT')
        self.alter(0x2e8+24*11+4, 'import')
        self.alter(0x5b8+2*11, 'version')

    def test_source(self):
        for old, new in (
            ('B 72', 'B 73'), ('B 255', 'B 0'), ('B 116', 'B 117'), ('B 22', 'B 21'),
            ('B 199', 'B 198'), ('B 239', 'B 238'), ('B 232', 'B 233'), ('B 26', 'B 25'),
            ('++ saveMapping', '++ copyDescriptor'), ('1494374', '1494375'), ('1498470', '1498469'),
            ('compared d RAX (-1)', 'compared d RAX 0'), ('1498476', '1498477'),
            ('setReg d R15', 'setReg d R14'), ('low d RBP', 'low d RBX'), ('1134874', '1134875'),
            ('FstatFrame', 'RetFrame'), ('MapFrame', 'FstatFrame'), ('<> W (-1)', '= W (-1)'),
            ('mapExecute 3', 'mapExecute 4'), ('mapExecute 6', 'mapExecute 5'),
            ('1498498', '1498499'), ('2633360', '2633344'), ('R14 = size', 'R14 = desc'),
            ('R15 = ptr', 'R15 = desc'), ('sp+40', 'sp+48'), ('1498486', '1498485'),
            ('store 8', 'store 4'),
        ):
            self.assertIn(old, self.src)
            with self.subTest(old=old), self.assertRaises(ValueError):
                check.inspect(self.raw, self.ins, self.src.replace(old, new))
