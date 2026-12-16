"""Mutate body, pointers, fields and counter controls after authenticating the ELF."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_loop as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the pinned image')
class MainLoopTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = path.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('unexpected ELF')
        cls.ins = check.instructions(path)
        cls.src = check.sources(Path(os.environ.get('X64_LOOP_SOURCE', check.meta.SOURCE.parent)))

    def test_original(self):
        result = check.inspect(self.raw, self.ins, self.src)
        self.assertEqual((result['code_bytes'], result['instructions'], result['sampled_cursors']),
                         (70, 18, 1440))
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def mutate_byte(self, pos, error):
        raw = bytearray(self.raw)
        raw[pos] ^= 1
        with self.subTest(offset=pos), self.assertRaisesRegex(ValueError, error):
            check.inspect(raw, self.ins, self.src)

    def test_code_and_padding(self):
        for pos in range(1494656, 1494731):
            self.mutate_byte(pos, 'padding|instruction bytes')

    def test_return_byte(self):
        self.mutate_byte(1495782, 'RET witness')

    def test_constants(self):
        for name, (_, a, _) in check.CONSTANTS.items():
            for pos in range(a, a + 8):
                self.mutate_byte(pos, name + ' value')

    def test_sources(self):
        for file, cases in zip(check.FILES, (
            [('B 205', 'B 204'), ('B 229', 'B 228'), ('B 44', 'B 43'),
             ('UB prefix =? 72', 'UB prefix =? 73'), ('Some (RCX, Reg r', 'Some (RAX, Reg r'),
             ('Flags (cf (status d))', 'Flags (cf f)'), ('U (regs d RBP) =? 1', 'U (regs d RBP) =? 0')],
            [('34359738368', '34359738367'), ('68719476736', '68719476737'),
             ('6253472382992', '6253472382976'), (':= 180.', ':= 179.'),
             ('i+1 =? count', 'i =? count'), ('4194303','4194304'), ('1498869', '1498870')],
            [('1494656', '1494657'), ('1493478', '1493479'), ('B 104', 'B 103'),
             ('B 235', 'B 234'),
             ('loadStride ++', 'loadOffset ++'), ('Slot d 0', 'Slot d 8'),
             ('drive loopExecute 14', 'drive loopExecute 15')],
            [('23 (State', '22 (State'), ('14 (State', '12 (State'),
             ('5 (State', '4 (State'), ('store 8', 'store 4')],
            [('1495782', '1495781'), ('1499878', '1499879'), ('180 0 d', '179 0 d'),
             ('(pc stop) returnAccept', '(pc stop) []'), ('1498871', '1498872'),
             ('ImageAt f b (dmem out) ->', ''), ('> U (hi out)', '>= U (hi out)')],
        )):
            for old, new in cases:
                with self.subTest(file=file, old=old), self.assertRaises(ValueError):
                    changed = dict(self.src)
                    changed[file] = changed[file].replace(old, new)
                    check.inspect(self.raw, self.ins, changed)
