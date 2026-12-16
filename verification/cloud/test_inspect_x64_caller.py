"""Mutate the authenticated image after verification of the original."""
import os
from pathlib import Path
import unittest

import inspect_x64_caller as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the authenticated image')
class CallerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        cls.loads = check.meta.check_header(check.meta.extract(cls.raw)['header'])
        source = check.meta.SOURCE.with_name('X64CallerBytes.v')
        cls.source = Path(os.environ.get('X64_CALLER_SOURCE',source)).read_text(encoding='ascii')
        cls.call = check.meta.SOURCE.with_name('X64ELFMainCall.v').read_text(encoding='ascii')
        cls.main = (Path(os.environ.get('CON_AGUA','/workspace/upstream-con-agua'))/'main.c').read_bytes()

    def inspect(self, raw=None, source=None, call=None, main=None):
        return check.inspect(raw or self.raw, self.loads, source or self.source, call or self.call,
                             main or self.main)

    def mutate(self, pos):
        raw = bytearray(self.raw)
        raw[pos] ^= 1
        with self.subTest(pos=pos), self.assertRaises(ValueError):
            self.inspect(raw)

    def test_image(self):
        result = self.inspect()
        self.assertEqual(result['new_code_bytes'], 68)
        self.assertEqual((result['ca_start'],result['ca_start_a']), (1675062,1500476))
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_all_instructions(self):
        for start, length in ((1494775,53), (1494933,20)):
            for pos in range(start,start+length):
                self.mutate(pos)

    def test_frame(self):
        for va in (0x16dc90,0x16dc96,0x16dca0,0x16dd18,0x16de5a-1,0x16de72,0x16de4c):
            self.mutate(va-4096)
        for pos in range(0x16c9be,0x16c9be+8):
            self.mutate(pos)

    def test_source(self):
        for old,new in [('1498871','1498872'),('B 253','B 252'),('B 185','B 184'),
                        ('readBase ++','readBase12 ++'),('copyBase12 ++','copyLengthBX ++')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                self.inspect(source=self.source.replace(old,new))
        with self.assertRaises(ValueError):
            self.inspect(call=self.call.replace('B 141','B 144'))
        with self.assertRaises(ValueError):
            self.inspect(main=self.main.replace(b'int jobs = 0;', b'int jobs = 2;'))


if __name__ == '__main__':
    unittest.main()
