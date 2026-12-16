"""Mutate mode and size tests, shared fallback and the first mmap call."""
import os
from pathlib import Path
from stat import S_ISREG
import unittest

import inspect_x64_main_map as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class FirstMapTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('wrong image')
        cls.ins = check.instructions(path)
        cls.src = check.sources(Path(os.environ.get('X64_MAP_SOURCE', check.meta.SOURCE.parent)))

    def test_original(self):
        out = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((out['rva'], out['code_bytes'], out['instructions']), (1498409, 61, 17))
        self.assertEqual(out['mmap_return'], out['rva']+out['code_bytes'])
        self.assertFalse(out['proof_acceptance'])
        self.assertFalse(out['full_port_complete'])

    def test_mode_size(self):
        mask = int.from_bytes(self.ins[1498409][0][1:], 'little')
        regular = int.from_bytes(self.ins[1498418][0][1:], 'little')
        required = self.ins[1498439][0][-1]
        for raw in (0, 1, (1 << 63)-1, 1 << 63, (1 << 64)-1):
            size = int.from_bytes(raw.to_bytes(8, 'little'), 'little', signed=True)
            cl = int(raw != 0 and raw >> 63 == 0)
            for mode in range(65536):
                al = int(mode & mask == regular)
                if ((al & cl) == required) != (S_ISREG(mode) and size > 0):
                    self.fail((mode, size, al, cl))

    def alter(self, pos, error):
        data = bytearray(self.raw)
        data[pos] ^= 1
        with self.subTest(offset=pos), self.assertRaisesRegex(ValueError, error):
            check.inspect(data, self.ins, self.src)

    def test_code(self):
        for start, length, error in [(1498405, 4, 'fallback'), (1498409, 61, 'instruction bytes'),
                                     (1498498, 3, 'fallback'), (1498470, 4, 'mmap return'),
                                     (2633344, 6, 'mmap GOT')]:
            for pos in range(start, start+length):
                self.alter(pos-4096, error)

    def test_import(self):
        self.alter(0x7c0+216+24*7+12, 'JUMP_SLOT')
        self.alter(0x2e8+24*10+4, 'import')
        self.alter(0x5b8+2*10, 'version')

    def test_source(self):
        cases = (
            [('argvExecute s with', 'testExecute s with'), ('readMem 4', 'readMem 8'),
             ('second - 144', 'second - 143'), ('byteReg src &&', 'byteReg src ||'),
             ('decodeRM 77', 'decodeRM 76'), ('decodeRM 69', 'decodeRM 68'),
             ('/ 256 * 256', '/ 256 * 16'), ('flags8 v (x <? y)', 'flags8 v (y <? x)')],
            [('61440', '61441'), ('32768', '32767'), ('0 <? X64Words.S', '0 <=? X64Words.S'),
             ('CE RAX', 'CNE RAX'), ('CG RCX', 'CGE RCX'), ('andBytes d RCX RAX', 'andBytes d RAX RCX'),
             ('d af) RCX 1', 'd af) RCX 0')],
            [('B 240', 'B 224'), ('B 64', 'B 63'), ('B 128', 'B 127'), ('B 148', 'B 149'),
             ('B 88', 'B 80'), ('B 246', 'B 245'), ('B 159', 'B 157'), ('B 193', 'B 192'),
             ('B 249', 'B 250'), ('B 54', 'B 55'), ('B 255', 'B 254'), ('B 186', 'B 185'),
             ('B 185', 'B 184'), ('B 232', 'B 233'), ('B 201', 'B 200'), ('B 26', 'B 25'),
             ('1494313', '1494314'), ('1498498', '1498497'), ('++ loadSize', '++ loadMode')],
            [('1134874', '1134873'), ('RDI = W 0', 'RDI = W 1'), ('RSI = size', 'RSI = path'),
             ('RDX = W 1', 'RDX = W 2'), ('RCX = W 2', 'RCX = W 1'),
             ('U desc', 'U size'), ('R9 = W 0', 'R9 = W 1'), ('store 8', 'store 4')],
            [('sp+72', 'sp+80'), ('sp+96', 'sp+88'), ('FstatFrame', 'RetFrame'),
             ('mapExecute 3', 'mapExecute 4'), ('mapExecute 13', 'mapExecute 12'),
             ('mapExecute 20', 'mapExecute 19'), ('eligible mode size = false', 'eligible mode size = true'),
             ('2633344', '2633345'), ('1498470', '1498471')],
        )
        for file, group in zip(check.FILES, cases):
            for old, new in group:
                changed = dict(self.src)
                self.assertIn(old, changed[file])
                changed[file] = changed[file].replace(old, new)
                with self.subTest(file=file, old=old), self.assertRaises(ValueError):
                    check.inspect(self.raw, self.ins, changed)
