"""Exercise literal, control flow and sampled range checks without executing the ELF."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_advise as check


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the authenticated image')
class MainAdviseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        elf = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = elf.read_bytes()
        if check.sha(cls.raw) != check.ELF_SHA:
            raise ValueError('unexpected ELF')
        cls.decoded = check.instructions(elf)
        src = check.meta.SOURCE.with_name('X64MainAdvise.v')
        cls.source = Path(os.environ.get('X64_MAIN_ADVISE_SOURCE', src)).read_text('ascii')

    def test_reference(self):
        result = check.inspect(self.raw, self.source, self.decoded)
        self.assertEqual((result['rva'], result['length'], result['instructions']), (1498827, 44, 10))
        self.assertEqual(result['sampled_ranges'], 1260)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_all_bytes(self):
        data = bytearray(self.raw)
        for pos in range(1494731, 1494775):
            with self.subTest(pos=pos), self.assertRaisesRegex(ValueError, 'hint bytes'):
                data[pos] ^= 1
                check.inspect(data, self.source, self.decoded)
            data[pos] ^= 1

    def test_rocq(self):
        for old, new in [('B 223', 'B 224'), ('B 238', 'B 237'), ('B 224', 'B 225'),
                         ('moveHi ++', 'moveLo ++'), ('B 118', 'B 119'), ('B 213', 'B 212'),
                         ('B 201', 'B 200'), ('B 235; B 79', 'B 235; B 80'),
                         ('B 14;', 'B 15;'), ('1494731', '1494730'), ('1498827', '1498828'),
                         ('1498859', '1498858'), ('1498816', '1498817'), ('1498869', '1498870'),
                         ('2633440', '2633441'), ('-2097152', '-2097151'),
                         ('<=? U (lo d)', '<? U (lo d)'), ('RDX = W 14', 'RDX = W 15')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                check.inspect(self.raw, self.source.replace(old, new), self.decoded)
