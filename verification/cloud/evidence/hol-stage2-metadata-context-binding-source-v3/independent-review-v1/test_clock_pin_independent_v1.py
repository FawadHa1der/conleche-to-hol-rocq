"""Pin-only source comparison; no clock producer or ordinary job is invoked."""
import ast
import hashlib
from pathlib import Path
import unittest

BASE = Path(__file__).absolute().parents[2]
OLD = BASE / 'hol-stage2-generation-clock-source-v2' / 'generation_clock_v2.py'
NEW = BASE / 'hol-stage2-generation-clock-source-v3' / 'generation_clock_v3.py'
BINDER = BASE / 'hol-stage2-metadata-context-binding-source-v3' / 'hol_stage2_linux_binding_v3.py'
OLD_PIN = b'7fbbfd129e9414807b43505273c55d300b681a18599e5bab7497244046020eb3'
NEW_PIN = b'683c90c04d50e564ed7b0855d470ee28ed6993f763eab45bb251ba8fa1ede1f2'


class PinOnly(unittest.TestCase):
    def test_exact_reviewed_source_hashes(self):
        self.assertEqual(hashlib.sha256(OLD.read_bytes()).hexdigest(),
                         '3aeaa45fc053338b0e358e17eee5659456fd0c08594c8c69fb2deabff84db37f')
        self.assertEqual(hashlib.sha256(NEW.read_bytes()).hexdigest(),
                         '34d278eea8a5516e2570682b354c20ada4757c6911a5980d5df99ce103bb2fe0')
        self.assertEqual(hashlib.sha256(BINDER.read_bytes()).hexdigest(), NEW_PIN.decode())

    def test_no_other_source_byte_changes(self):
        old = OLD.read_bytes()
        self.assertEqual(old.count(OLD_PIN), 1)
        self.assertEqual(NEW.read_bytes(), old.replace(OLD_PIN, NEW_PIN))

    def test_binder_constant_is_new_reviewed_source(self):
        assignments = [n for n in ast.parse(NEW.read_text()).body if isinstance(n, ast.Assign)
                       and any(isinstance(t, ast.Name) and t.id == 'BINDER_SHA' for t in n.targets)]
        self.assertEqual(len(assignments), 1)
        self.assertEqual(ast.literal_eval(assignments[0].value), NEW_PIN.decode())


if __name__ == '__main__':
    unittest.main(verbosity=2)
