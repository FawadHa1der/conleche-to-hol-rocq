"""Mutation checks against an authenticated image and its static disassembly."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_setup as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the authenticated image')
class MainSetupTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        elf = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = elf.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('unexpected ELF')
        cls.decoded = check.instructions(elf)
        src = check.meta.SOURCE.with_name('X64MainArgv.v')
        cls.source = Path(os.environ.get('X64_MAIN_ARGV_SOURCE', src)).read_text('ascii')
        up = Path(os.environ.get('CON_AGUA', '/workspace/upstream-con-agua'))
        cls.main = (up / 'main.c').read_bytes()
        cls.asm = (up / 'checker.s').read_bytes()

    def inspect(self, raw=None, source=None, decoded=None):
        return check.inspect(raw or self.raw, self.main, self.asm, source or self.source,
                             decoded or self.decoded)

    def test_image(self):
        report = self.inspect()
        self.assertEqual((report['instructions'], report['branch_count'], len(report['calls'])),
                         (156, 26, 14))
        self.assertFalse(report['proof_acceptance'])
        self.assertFalse(report['full_port_complete'])

    def test_interval(self):
        raw = bytearray(self.raw)
        for pos in range(check.START-4096, check.END-4096):
            with self.subTest(pos=pos), self.assertRaisesRegex(ValueError, 'wrong instruction'):
                raw[pos] ^= 1
                self.inspect(raw=raw)
            raw[pos] ^= 1

    def test_literals(self):
        raw = bytearray(self.raw)
        for start in [3764] + [v[1] for v in check.CONSTANTS.values()]:
            for pos in range(start, start+8):
                with self.subTest(pos=pos), self.assertRaisesRegex(ValueError, 'prefix bytes|ELF value'):
                    raw[pos] ^= 1
                    self.inspect(raw=raw)
                raw[pos] ^= 1

    def test_disassembly(self):
        mutant = dict(self.decoded)
        raw, ins = mutant[1498279]
        mutant[1498279] = raw, ins.replace('16dfc5', '16dfc4')
        with self.assertRaisesRegex(ValueError, 'relative target'):
            self.inspect(decoded=mutant)
        mutant = dict(self.decoded)
        raw, ins = mutant[1498306]
        mutant[1498306] = raw, ins.replace('strncmp', 'strcmp')
        with self.assertRaisesRegex(ValueError, 'PLT call order'):
            self.inspect(decoded=mutant)

    def test_rocq_literals(self):
        for old, new in [('B 73;', 'B 74;'), ('B 126;', 'B 125;'), ('B 140;', 'B 141;'),
                         ('B 121;', 'B 122;'), ('B 106;', 'B 107;'), ('B 232 ::', 'B 233 ::'),
                         ('firstArg ++', 'saveArgc ++'), ('1494177', '1494176'),
                         ('1498273', '1498272'), ('1499077', '1499076'),
                         ('1498311', '1498310'), ('2633280', '2633279')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.inspect(source=self.source.replace(old, new))
