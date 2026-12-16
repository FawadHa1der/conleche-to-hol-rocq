"""Reject mutations of the open result, jobs spill, fstat call and return."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_fstat as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class FirstFstatTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('wrong image')
        cls.ins = check.instructions(path)
        cls.src = check.sources(Path(os.environ.get('X64_FSTAT_SOURCE', check.meta.SOURCE.parent)))

    def test_original(self):
        out = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((out['rva'], out['code_bytes'], out['instructions']), (1498378, 31, 9))
        self.assertEqual(out['stat_buffer']-out['jobs_slot'], 8)
        self.assertEqual(out['metadata'], out['fstat_return']+4)
        self.assertFalse(out['proof_acceptance'])
        self.assertFalse(out['full_port_complete'])

    def alter(self, pos, error):
        data = bytearray(self.raw)
        data[pos] ^= 1
        with self.subTest(offset=pos), self.assertRaisesRegex(ValueError, error):
            check.inspect(data, self.ins, self.src)

    def test_code(self):
        for start, length, error in [(1498373, 5, 'incoming CALL'), (1498378, 31, 'instruction bytes'),
                                     (1499671, 5, 'open error'), (1498498, 3, 'fallback'),
                                     (1498409, 5, 'fstat success'), (2633328, 6, 'fstat GOT')]:
            for pos in range(start, start+length):
                self.alter(pos-4096, error)

    def test_fstat_import(self):
        self.alter(0x7c0+216+24*6+12, 'JUMP_SLOT')
        self.alter(0x2e8+24*9+4, 'import')
        self.alter(0x5b8+2*9, 'version')

    def test_source(self):
        cases = (
            [('B 192', 'B 193'), ('B 136', 'B 137'), ('B 197', 'B 198'),
             ('B 92', 'B 91'), ('B 40', 'B 41'), ('B 199', 'B 198'),
             ('B 75', 'B 76'), ('B 89', 'B 88'), ('1494282', '1494283'),
             ('++ testStat', '++ saveFd'), ('1499671', '1499670'), ('1498498', '1498499'),
             ('low d RAX','low d RBX'), ('1134923', '1134922')],
            [('1498378', '1498377'), ('1498405', '1498404'), ('2633328', '2633330'),
             ('sp+40', 'sp+32'), ('sp+48', 'sp+40'), ('sp+8', 'sp+16'),
             ('stop RBX', 'stop RCX'), ('stop R12', 'stop R14'), ('stop RBP', 'stop RSP'),
             ('RDI = desc', 'RDI = jobs'), ('store 8', 'store 4'),
             ('0 <= sign32', '0 < sign32'), ('argvExecute 8', 'argvExecute 7'),
             ('1498409', '1498408')],
        )
        for file, group in zip(check.FILES, cases):
            for old, new in group:
                changed = dict(self.src)
                self.assertIn(old, changed[file])
                changed[file] = changed[file].replace(old, new)
                with self.subTest(file=file, old=old), self.assertRaises(ValueError):
                    check.inspect(self.raw, self.ins, changed)
