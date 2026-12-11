"""Source-only successor pin/conservation checks. No operational entry runs."""
import ast
import hashlib
from pathlib import Path
import unittest

HERE = Path(__file__).absolute().parent
OLD = (HERE.parent / 'hol-stage2-generation-clock-source-v2/generation_clock_v2.py').read_bytes()
NEW = (HERE / 'generation_clock_v3.py').read_bytes()
BINDER = (HERE.parent / 'hol-stage2-metadata-context-binding-source-v3/hol_stage2_linux_binding_v3.py').read_bytes()
BEFORE = b'7fbbfd129e9414807b43505273c55d300b681a18599e5bab7497244046020eb3'
AFTER = b'683c90c04d50e564ed7b0855d470ee28ed6993f763eab45bb251ba8fa1ede1f2'


class PinTests(unittest.TestCase):
    def test_sealed_baseline(self):
        self.assertEqual(hashlib.sha256(OLD).hexdigest(), '3aeaa45fc053338b0e358e17eee5659456fd0c08594c8c69fb2deabff84db37f')

    def test_exact_binder_pin(self):
        self.assertEqual(hashlib.sha256(BINDER).hexdigest().encode(), AFTER)
        node = next(n for n in ast.parse(NEW).body if isinstance(n, ast.Assign) and
                    isinstance(n.targets[0], ast.Name) and n.targets[0].id == 'BINDER_SHA')
        self.assertEqual(node.value.value.encode(), AFTER)

    def test_only_one_pin_changed(self):
        self.assertEqual(OLD.count(BEFORE), 1)
        self.assertEqual(NEW, OLD.replace(BEFORE, AFTER))

    def test_every_function_and_class_unchanged(self):
        def members(raw):
            return {n.name: ast.dump(n) for n in ast.parse(raw).body if
                    isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        self.assertEqual(members(OLD), members(NEW))


if __name__ == '__main__': unittest.main()
