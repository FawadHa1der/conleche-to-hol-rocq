"""Check the stack layout and mutate the prologue independently of the ELF digest."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_prologue as main


@unittest.skipUnless(os.getenv('X64_CHECKER_ELF'), 'requires pinned checker ELF')
class MainEntry(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = Path(os.environ['X64_CHECKER_ELF']).read_bytes()
        cls.loads = main.meta.check_header(main.meta.extract(cls.raw)['header'])
        cls.src = main.sources(main.meta.SOURCE.parent)

    def test_header_and_stack(self):
        report = main.inspect(self.raw, self.loads, self.src)
        self.assertEqual(report['elf_sha256'], main.meta.ELF_SHA)
        self.assertEqual(report['bytes'], '554157415641554154534881ec48010000')
        self.assertEqual(report['job_count_pc'] - report['setup_pc'], 598)
        self.assertEqual(report['local_bytes'], 328)
        self.assertEqual([s['register'] for s in report['push_slots']],
                         ['RBP', 'R15', 'R14', 'R13', 'R12', 'RBX'])
        self.assertEqual([s['offset'] for s in report['push_slots']], list(range(376, 328, -8)))
        for k in ('setup_execution_proved', 'proof_acceptance', 'full_port_complete'):
            self.assertFalse(report[k])

    def test_each_prologue_byte(self):
        for pos in range(1494160, 1494177):
            changed = bytearray(self.raw)
            changed[pos] ^= 1
            with self.subTest(offset=pos), self.assertRaises(ValueError):
                main.inspect(changed, self.loads, self.src)

    def test_source_claims(self):
        for name, original, changed in [
                ('X64MainPrologue', '1498256 + bias', '1498257 + bias'),
                ('X64MainPrologue', '1498273 + bias', '1498272 + bias'),
                ('X64MainPrologue', 'pushBP ++ push15', 'push15 ++ pushBP'),
                ('X64MainPrologue', 'B 236', 'B 237'),
                ('X64MainPrologue', 'W 328 in', 'W 320 in'),
                ('X64MainPrologue', 'RBP bits', 'RBX bits'),
                ('X64MainPrologue', '(sp+368)%nat _ R15', '(sp+360)%nat _ R15'),
                ('AguaLELFMainPrologue', 'FileAt f 1494160', 'FileAt f 1494168'),
                ('AguaLELFMainPrologue', 'drive pltExecute 7', 'drive pltExecute 6'),
                ('AguaLELFMainSetup', 'k < stackPointer+392', 'k < stackPointer+384'),
                ('AguaLELFMainSetupWitness', '(regs d) after target', '(regs after) after target')]:
            self.assertIn(original, self.src[name])
            source = {**self.src, name: self.src[name].replace(original, changed)}
            with self.subTest(module=name, change=changed), self.assertRaises(ValueError):
                main.inspect(self.raw, self.loads, source)


if __name__ == '__main__':
    unittest.main()
