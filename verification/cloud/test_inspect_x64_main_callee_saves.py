"""Mutation tests for the ELF correspondence of X64MainCalleeSaves."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_callee_saves as saved


@unittest.skipUnless(os.getenv('X64_CHECKER_ELF'), 'requires pinned checker ELF')
class CalleeSaves(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        cls.loads = saved.meta.check_header(saved.meta.extract(cls.raw)['header'])
        cls.src = saved.sources(saved.meta.SOURCE.parent)

    def test_image(self):
        report = saved.inspect(self.raw, self.loads, self.src)
        self.assertEqual(report['elf_sha256'], saved.meta.ELF_SHA)
        self.assertEqual([s['opcode'] for s in report['slots']],
                         ['5b', '415c', '415d', '415e', '415f', '5d'])
        self.assertEqual([s['sp_offset'] for s in report['slots']], list(range(336, 384, 8)))
        self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])

    def test_bytes_without_hash_guard(self):
        # Change each byte in both sequences. Check actual content after authenticating once.
        for pc in [*range(saved.frame.MAIN, saved.frame.MAIN + 10), *range(1499062, 1499072)]:
            raw = bytearray(self.raw)
            raw[saved.meta.file_offset(self.loads, pc, 1, 5)] ^= 1
            with self.subTest(pc=pc), self.assertRaises(ValueError):
                saved.inspect(raw, self.loads, self.src)

    def test_claims(self):
        for module, old, new in [
            ('X64MainCalleeSaves', '(RBX,bx)', '(RBX,bp)'),
            ('X64MainCalleeSaves', '(R12,r12)', '(R13,r12)'),
            ('X64MainCalleeSaves', 'regs d R13 = rs R13', 'regs d R13 = rs R14'),
            ('X64MainCalleeSaves', 'RSP) 8)) r', 'RSP) 7)) r'),
            ('X64MainCalleeSaves', 'savedWord (rs r)', 'savedWord (rs RBP)'),
            ('X64MainTail', 'B 65; B 94', 'B 65; B 95'),
            ('X64Memory', 'byteAt j (v/256)', 'byteAt j (v/255)'),
            ('AguaLELFCallerStack', '(seq 0 8)', '(seq 1 8)'),
            ('AguaLELFCallerStack', 'rs R15', 'rs RBP'),
            ('AguaLELFTailImage', 'putBuffer (sp+336)', 'putBuffer (sp+335)'),
            ('AguaLELFTailABI', 'mod 16 = 8', 'mod 16 = 0'),
            ('AguaLELFTailABI', 'Some (U target)', 'Some (U (W 0))'),
            ('AguaLELFTailABI', 'regs next RDI =', 'regs next RSI =')]:
            source = self.src[module]
            self.assertIn(old, source)
            changed = {**self.src, module: source.replace(old, new)}
            with self.subTest(module=module, old=old), self.assertRaises(ValueError):
                saved.inspect(self.raw, self.loads, changed)


if __name__ == '__main__':
    unittest.main()
