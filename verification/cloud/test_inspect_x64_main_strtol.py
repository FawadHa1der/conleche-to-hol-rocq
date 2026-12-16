"""Mutations of main's strtol return, option count, filename load and open."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_strtol as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class StrtolTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('wrong image')
        cls.ins = check.instructions(path)
        cls.src = check.sources(Path(os.environ.get('X64_STRTOL_SOURCE', check.meta.SOURCE.parent)))

    def test_original(self):
        out = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((out['rva'], out['code_bytes'], out['instructions']), (1498336, 42, 12))
        self.assertEqual(out['open_return'], out['rva']+out['code_bytes'])
        self.assertFalse(out['proof_acceptance'])
        self.assertFalse(out['full_port_complete'])

    def alter(self, pos, error):
        data = bytearray(self.raw)
        data[pos] ^= 1
        with self.subTest(offset=pos), self.assertRaisesRegex(ValueError, error):
            check.inspect(data, self.ins, self.src)

    def test_code(self):
        for start, length, error in [(1498336, 42, 'instruction bytes'), (1498315, 2, 'unmatched'),
                                     (1498332, 4, 'strtol PLT'), (1499596, 7, 'jobs error'),
                                     (1499077, 7, 'usage'), (1498378, 2, 'open return'),
                                     (2633312, 6, 'open GOT')]:
            for pos in range(start, start+length):
                self.alter(pos-4096, error)

    def test_open_import(self):
        self.alter(0x7c0+216+24*5+12, 'JUMP_SLOT')
        self.alter(0x2e8+24*8+4, 'import')
        self.alter(0x5b8+2*8, 'version')

    def test_source(self):
        cases = (
            [('UB op =? 255', 'UB op =? 254'), ('decodeRM 0 args', 'decodeRM 72 args'),
             ('Some (RCX, Reg', 'Some (RAX, Reg'), ('cmpFlags32 x 1', 'cmpFlags32 x 2'),
             ('cf (status d)', 'cf f'), ('lo32 (x-1)', 'lo32 x'),
             ('testExecute s with', 'loopExecute s with'), ('test CLE', 'test CL')],
            [('B 219', 'B 218'), ('B 142', 'B 143'), ('B 198', 'B 199'), ('B 205', 'B 206'),
             ('B 253', 'B 252'), ('B 133', 'B 132'), ('B 102', 'B 103'), ('B 86', 'B 85'),
             ('1494240', '1494241'), ('1498353', '1498352'), ('1499596', '1499597'),
             ('1499077', '1499076'), ('++ wrongCount', '++ testJobs')],
            [('1498373', '1498372'), ('1498378', '1498377'), ('2633312', '2633328'),
             ('regs out RSI = W 0', 'regs out RSI = W 1'), ('store 8', 'store 4'),
             ('regs out RBX = jobs', 'regs out RBP = jobs')],
            [('1498336', '1498337'), ('(regs d RSI) 8', '(regs d RSI) 16'),
             ('(regs d RSI) 16', '(regs d RSI) 8'), ('6 (argc d) 3', '6 (argc d) 2'),
             ('4 (argc d) 2', '5 (argc d) 2'), ('jobCount stop <= 0', 'jobCount stop < 0'),
             ('regs sent R14', 'regs sent R15'), ('load 8 m ptr', 'load 4 m ptr')],
        )
        for file, group in zip(check.FILES, cases):
            for old, new in group:
                changed = dict(self.src)
                self.assertIn(old, changed[file])
                changed[file] = changed[file].replace(old, new)
                with self.subTest(file=file, old=old), self.assertRaises(ValueError):
                    check.inspect(self.raw, self.ins, changed)
