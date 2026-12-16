"""Mutate current-memory instruction pins, local offsets, branches and ELF imports."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_region as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class RegionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('wrong image')
        cls.ins = check.instructions(path)
        folder = Path(os.environ.get('X64_REGION_SOURCE', check.meta.SOURCE.parent))
        cls.src = check.sources(folder, check.meta.SOURCE.parent)

    def test_original(self):
        out = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((out['code_bytes'], out['instructions']), (104, 26))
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
                self.alter(pos-4096, 'instruction bytes ' + label)
        for start, count, error in [(1498481, 5, 'mapped close'), (1498752, 7, 'slot loop')]:
            for pos in range(start, start+count):
                self.alter(pos-4096, error)
        for pos in range(1493438, 1493446):
            self.alter(pos, 'region constant')

    def test_imports(self):
        for plt, ordinal in [(2633392, 13), (2633360, 11), (2633344, 10)]:
            for pos in range(plt-4096, plt-4096+6):
                self.alter(pos, 'GOT')
            self.alter(0x7c0+216+24*(ordinal-3)+12, 'JUMP_SLOT')
            self.alter(0x2e8+24*ordinal+4, 'import')
            self.alter(0x5b8+2*ordinal, 'version')

    def test_operands(self):
        word = 1 << 64
        self.assertEqual(int.from_bytes(self.ins[1498724][0][2:], 'little'), 0xffffffff)
        self.assertEqual(int.from_bytes(self.ins[1498719][0][1:], 'little'), 2 | 32 | 16384)
        self.assertEqual(int.from_bytes(self.ins[1498714][0][1:], 'little'), 1 | 2)
        self.assertEqual(self.ins[1498709][0][-1]+8, 16)
        cmp = self.ins[1498742][0]
        sentinel = int.from_bytes(cmp[3:], 'little', signed=True) % word
        for rax in (0, 1, 0xffffffff, (1 << 63)-1, 1 << 63, word-2, word-1):
            self.assertEqual((rax - sentinel) % word == 0, rax == word-1)
            signed = int.from_bytes(rax.to_bytes(8, 'little'), 'little', signed=True)
            self.assertEqual(rax >> 63 == 0, signed >= 0)
            self.assertEqual(signed == 0, rax == 0)

    def test_source(self):
        cases = (
            ['mapExecute s with', 'modrm =? 5', 'nth_error tail 4', 'code-184+8',
             'writeMem 1', 'Imm32 r x'],
            ['2642648', 'B 91', 'B 199', '1144155', 'then 1498486', 'then 3%nat', 'resultMem'],
            ['1493438', 'B 110', 'B 139', 'B 49', 'B 116', 'B 186', 'B 185', 'B 184',
             'B 201', 'B 14', '(-5266)', 'RAX RSI', 'UpperImm R8', '1134606', '++ getSize'],
            ['RDI = W 0', 'RDX = W 3', 'RCX = W 16418', '4294967295', 'R9 = W 0',
             'sp+16', '1498738', 'closeExecute 9'],
            ['B 36', 'B 174', '1499694', 'sp+8', 'closeExecute 4', 'closeExecute 23',
             '180 0 d out', 'Returns act', 'Kept d final'],
            ['Slot final 32', 'Slot final 0', 'Slot final 8', 'closeExecute 10', 'closeExecute 12',
             'startPC b', '1500476', '1498924', 'X64ELFMainCall.call_step', 'to_phase_a'],
            ['B 75', 'B 234', 'B 41', 'B 191', 'add ptr size', 'sub cap size', '1134783',
             'closeExecute 5'],
            ['B 133', 'B 121', 'B 198', 'B 11', 'B 71', '1134663', 'then 1498690',
             'closeExecute 8', 'closeExecute 6', 'CloseAtCall false', 'RAX) size'],
            ['if mapped then 3', 'closeLength mapped', 'regionStores b sp', '2633344',
             'RegionFrame', 'closeExecute 4', 'closeExecute 23', '180 0 d first',
             'base final rest', 'Serial Few', 'Phase Many'],
            ['B 239', 'B 248'],
        )
        for file, group in zip(check.FILES+(check.SHARED,), cases):
            for old in group:
                changed = dict(self.src)
                self.assertIn(old, changed[file])
                changed[file] = changed[file].replace(old, old[:-1]+'?')
                with self.subTest(file=file, old=old), self.assertRaises(ValueError):
                    check.inspect(self.raw, self.ins, changed)
