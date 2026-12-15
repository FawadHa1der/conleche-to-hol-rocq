"""Check every byte after the authenticated main CALL and the Rocq witness literals."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_tail as tail


@unittest.skipUnless(os.environ.get('X64_CHECKER_ELF'), 'set X64_CHECKER_ELF to the validated binary')
class MainTailTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.binary = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        cls.moves = tail.meta.SOURCE.with_name('X64MainMoves.v').read_text(encoding='ascii')
        source = tail.meta.SOURCE.with_name('X64MainTail.v')
        cls.tail = Path(os.environ.get('X64_MAIN_TAIL_SOURCE', source)).read_text(encoding='ascii')
        cls.loads = tail.meta.check_header(tail.meta.extract(cls.binary)['header'])

    def test_image(self):
        result = tail.inspect(self.binary, self.loads, self.moves, self.tail)
        self.assertEqual(result['print_verdict'], 1499808)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_mutations(self):
        for i in range(28):
            raw = bytearray(self.binary)
            raw[1494953 + i] ^= 1
            with self.subTest(i=i), self.assertRaisesRegex(ValueError, 'continuation bytes'):
                tail.inspect(raw, self.loads, self.moves, self.tail)

    def test_sources(self):
        for old, new in [('B 196', 'B 197'), ('1499808', '1499809'),
                         ('r12 ++ r13', 'r13 ++ r12'), ('B 219', 'B 218'), ('B 233', 'B 232')]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                tail.inspect(self.binary, self.loads, self.moves, self.tail.replace(old, new))
        with self.assertRaises(ValueError):
            tail.inspect(self.binary, self.loads, self.moves.replace('B 199', 'B 200'), self.tail)


if __name__ == '__main__':
    unittest.main()
