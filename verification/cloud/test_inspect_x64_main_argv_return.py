"""Reject mutations of the argv return instructions, imports and source claims."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_argv_return as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class ArgvReturnTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('wrong image')
        cls.ins = check.instructions(path)
        cls.src = check.sources(Path(os.environ.get('X64_ARGV_SOURCE', check.meta.SOURCE.parent)))

    def test_original(self):
        out = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((out['rva'], out['code_bytes'], out['instructions']), (1498311, 25, 8))
        self.assertEqual(out['calls']['strncmp']['return_rva'], out['rva'])
        self.assertEqual(out['calls']['__isoc23_strtol']['return_rva'], out['rva']+25)
        self.assertFalse(out['proof_acceptance'])
        self.assertFalse(out['full_port_complete'])

    def alter(self, pos, error):
        data = bytearray(self.raw)
        data[pos] ^= 1
        with self.subTest(offset=pos), self.assertRaisesRegex(ValueError, error):
            check.inspect(data, self.ins, self.src)

    def test_code(self):
        for start, length, error in [(1498306, 5, 'direct CALL'), (1498311, 25, 'instruction bytes'),
                                     (1498336, 3, 'strtol return'), (1498353, 3, 'argc recheck'),
                                     (1499878, 1, 'RET opcode')]:
            for pos in range(start, start + length):
                self.alter(pos-4096, error)

    def test_dynamic_imports(self):
        for row, (_, plt, _, ident, _, _, _) in enumerate(check.IMPORTS.values(), 3):
            for j in range(6):
                self.alter(plt-4096+j, 'PLT jump')
            self.alter(0x7c0+216+24*row+12, 'JUMP_SLOT')
            self.alter(0x2e8+24*ident+4, 'import')
            self.alter(0x5b8+2*ident, 'version')

    def test_source(self):
        cases = (
            [('UB op =? 133', 'UB op =? 132'), ('decodeRM 0 args', 'decodeRM 72 args'),
             ('reg_eq_dec r q', 'reg_eq_dec q q'), ('lo32 (U', 'Z.abs (U'),
             ('false af false', 'true af false'), ('loopExecute s with', 'pltExecute s with')],
            [('B 192', 'B 193'), ('B 219', 'B 218'), ('B 36', 'B 35'), ('B 199', 'B 198'),
             ('B 112', 'B 111'), ('1494215', '1494216'), ('1498353', '1498352'),
             ('++ nullEnd', '++ skipPrefix'), ('negb (low', 'negb (U'), ('1134960', '1134961')],
            [('1498311', '1498310'), ('1498336', '1498335'), ('1498353', '1498352'),
             ('testExecute 4', 'testExecute 3'), ('testExecute 9', 'testExecute 8'),
             ('RAX <> 0', 'RAX = 0'), ('offset arg 7', 'offset arg 6'),
             ('RDX = W 10', 'RDX = W 16'), ('RSP = callSP d', 'RSP = regs d RSP'),
             ('execute_ret', 'other'), ('store 8', 'store 4'), ('2633296', '2633280')],
        )
        for file, group in zip(check.FILES, cases):
            for old, new in group:
                changed = dict(self.src)
                self.assertIn(old, changed[file])
                changed[file] = changed[file].replace(old, new)
                with self.subTest(file=file, old=old), self.assertRaises(ValueError):
                    check.inspect(self.raw, self.ins, changed)
