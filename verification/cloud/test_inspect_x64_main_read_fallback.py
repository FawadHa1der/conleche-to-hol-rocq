"""Regression checks for fallback, stat fields, null and capacity guards."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_read_fallback as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class ReadFallbackTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('wrong image')
        cls.ins = check.instructions(path)
        folder = Path(os.environ.get('X64_FALLBACK_SOURCE', check.meta.SOURCE.parent))
        cls.src = check.sources(folder, check.meta.SOURCE.parent)

    def test_original(self):
        out = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((out['code_bytes'], out['instructions']), (111, 26))
        self.assertEqual((out['second_stat'], out['st_size']), (192, 240))
        self.assertFalse(out['full_port_complete'])
        self.assertFalse(out['proof_acceptance'])

    def alter(self, pos, error):
        data = bytearray(self.raw)
        data[pos] ^= 1
        with self.subTest(offset=pos), self.assertRaisesRegex(ValueError, error):
            check.inspect(data, self.ins, self.src)

    def test_code(self):
        for _, label, start, stop, _, _ in check.BLOCKS:
            for pos in range(start, stop):
                self.alter(pos-4096, 'instruction bytes '+label)
        for start in (1498407, 1498442, 1498474):
            for pos in range(start, start+2):
                self.alter(pos-4096, 'incoming fallback')
        for start, count in [(1499633, 5), (1498635, 3)]:
            for pos in range(start, start+count):
                self.alter(pos-4096, 'branch continuation')

    def test_imports(self):
        for plt, ordinal in [(2633328, 9), (2633376, 12), (2633392, 13)]:
            for pos in range(plt-4096, plt-4096+6):
                self.alter(pos, 'GOT')
            self.alter(0x7c0+216+24*(ordinal-3)+12, 'JUMP_SLOT')
            self.alter(0x2e8+24*ordinal+4, 'import')
            self.alter(0x5b8+2*ordinal, 'version')

    def test_capacity(self):
        default = int.from_bytes(self.ins[1498531][0][1:], 'little')
        delta = self.ins[1498524][0][-1]
        word = 1 << 64
        for x in [0, 1, 65534, 65535, 65536, 1 << 32, (1 << 63)-1, 1 << 63, word-2, word-1]:
            length = int.from_bytes(x.to_bytes(8, 'little'), 'little', signed=True)
            for rax in [0, 1, 2, (1 << 32)-1, 1 << 32, (1 << 32)+1, 1 << 63, word-1]:
                r13 = (x + delta) % word
                if x >> 63 or x == 0:
                    r13 = default
                if rax & 0xffffffff:
                    r13 = default
                self.assertEqual(r13, length+1 if rax % (1 << 32) == 0 and length > 0 else 65536)
                self.assertTrue(1 <= r13 <= 1 << 63)

    def test_source(self):
        cases = (
            ['B 227', 'B 184', 'B 220', '++ secondPtr', 'sp+192', 'RSP) 184', '1134812',
             'closeExecute 4', '1494402'],
            ['B 140', 'B 105', 'B 201', 'B 185', 'B 78', 'B 192', 'B 69', 'B 239', 'B 230',
             '++ plusOne', '0 <? X64Words.S', 'U size + 1', 'W 65536', 'rc =? 0', 'Slot d 232',
             'Cmov CLE', 'Cmov CNE', 'Imm32 RCX', 'closeExecute 7', '1494420'],
            ['1134822', 'sp+240', 'closeExecute 10', 'low stop RAX'],
            ['B 102', 'B 46', 'B 15', 'B 31', 'B 132', 'B 0', 'UB cs =? 46', 'UB esc =? 15',
             'UB op =? 31', 'decodeRM 0 tail', 'RAX,Mem', 'offset p 14', 'match closeExecute'],
            ['B 133', 'B 46', 'B 246', 'B 79', 'B 238', 'B 57', '++ padding', '1499633',
             'Zero32 R14', 'R14,Sc1', 'RM (Reg R13)', '1498635', 'readExecute 6', '1494458'],
            ['BufferFrame', 'regs sent R13', 'RDX = cap', 'RAX = W 0', 'RAX <> W 0',
             'readExecute 14', 'cap (regs stop RAX)'],
            ['Reports report', 'AllocatesBuffer alloc', 'readExecute 4', 'readExecute 10',
             'readExecute 3', 'readExecute 14', 'low reply RAX', '2633392'],
            ['B 239', 'B 199'],
            ['B 75', 'B 191'],
        )
        for file, group in zip(check.FILES+check.SHARED, cases):
            for old in group:
                changed = dict(self.src)
                self.assertIn(old, changed[file])
                changed[file] = changed[file].replace(old, old[:-1]+'?')
                with self.subTest(file=file, old=old), self.assertRaises(ValueError):
                    check.inspect(self.raw, self.ins, changed)
