"""Check stack claims and reject mutations at the six PLT return sites."""
import os
from pathlib import Path
import unittest

import inspect_x64_main_return as frame


@unittest.skipUnless(os.getenv('X64_CHECKER_ELF'), 'requires pinned checker ELF')
class ReturnFrame(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = Path(os.environ['X64_CHECKER_ELF'])
        cls.raw = cls.path.read_bytes()
        cls.root = frame.meta.SOURCE.parent
        cls.sources = frame.read_sources(cls.root)
        cls.paths = frame.routes(cls.raw, cls.sources)

    def test_pinned_image(self):
        result = frame.check(self.path, self.root, Path(os.getenv('CON_AGUA', '/workspace/upstream-con-agua')))
        self.assertEqual(result['elf_sha256'], frame.meta.ELF_SHA)
        self.assertEqual(result['frame']['saved_slots'],
                         dict(RBX=336, R12=344, R13=352, R14=360, R15=368, RBP=376))
        self.assertEqual(result['frame']['exit_sp'], 392)
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_main_bytes(self):
        for pc in [*range(frame.MAIN, frame.MAIN+17), *range(1499044, 1499077), 1499808]:
            raw = bytearray(self.raw)
            raw[pc-4096] ^= 1
            with self.subTest(pc=pc), self.assertRaises(ValueError):
                frame.stack(raw, self.sources)

    def test_outputs(self):
        for name, (ret, status) in {
            'Accept': (1499875, 0), 'Resource': (1499891, 3), 'Ok': (1499858, 3),
            'Decline': (1500006, 2), 'Reject': (1499985, 1), 'Error': (1500027, 3)
        }.items():
            p = self.paths[name]
            self.assertEqual((p['resume_pc'], p['status']), (ret, status))
            self.assertEqual(p['steps'], 4 if name in ('Resource', 'Ok') else 3)
            self.assertEqual(p['loaded_resume_pc'], ret+4194304)

    def test_call_jump_status_pop_ret_bytes(self):
        for name, p in self.paths.items():
            for pc in [*range(p['call_pc'], p['ret_pc']+1), *range(p['plt'], p['plt']+6)]:
                if p['steps'] == 4 and p['resume_pc']+5 <= pc < p['status_pc']:
                    continue  # unrelated instructions skipped by JMP
                raw = bytearray(self.raw)
                raw[pc-4096] ^= 1
                with self.subTest(name=name, pc=pc), self.assertRaises(ValueError):
                    frame.routes(raw, self.sources)

    def test_stack_claims(self):
        for module, old, new in (
                ('X64MainReturnFrame', 'i < 16', 'i < 15'),
                ('X64MainReturnFrame', 'i < 207', 'i < 206'),
                ('X64MainReturnFrame', 'site b 1499827', 'site b 1499828'),
                ('X64MainReturnFrame', 'regs old RSP) (W 8)', 'regs old RSP) (W 16)'),
                ('X64MainReturnFrame', 'sp+384', 'sp+383'),
                ('X64MainReturnFrame', 'sp+376', 'sp+377'),
                ('AguaLELFChecker', '70368744177688', '70368744177696'),
                ('AguaLELFCallerStack', 'rs R14', 'rs RBX'),
                ('X64Resident', 'sp+368', 'sp+360'),
                ('X64CallHoare', 'RSP) (W 8)', 'RSP) (W 12)')):
            sources = self.sources.copy()
            sources[module] = sources[module].replace(old, new)
            with self.subTest(module=module, old=old), self.assertRaises(ValueError):
                frame.stack(self.raw, sources)

    def test_return_claims(self):
        for module, old, new in (
                ('X64OutputBoundary', 'then 1499875', 'then 1499876'),
                ('X64OutputBoundary', 'then 3', 'then 0'),
                ('X64OutputTagged', 'then 1500006', 'then 1500007'),
                ('X64OutputCalls', 'site b 1500027', 'site b 1500026'),
                ('X64OutputReturn', '1499891 d bits 1500027', '1499891 d bits 1500028'),
                ('AguaLSourceOutput', 'Plain _ => 3', 'Plain _ => 0')):
            sources = self.sources.copy()
            sources[module] = sources[module].replace(old, new)
            with self.subTest(module=module, old=old), self.assertRaises(ValueError):
                frame.routes(self.raw, sources)


if __name__ == '__main__':
    unittest.main()
