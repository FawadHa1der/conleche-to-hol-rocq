#!/usr/bin/env python3
"""Additional source/lineage/alias regressions for the read-only v3 auditor."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import unittest
from unittest.mock import patch

import test_review_rocq_main_certified_v3 as base
from test_rocq_extend import GOOD_SUMMARY, sha
candidate = base.candidate

class ExtraTests(base.CompletedAuditTests):
    # Reuse fixture helpers, not the base test methods (removed below).
    def mutation(self, mode):
        c = self.case()
        if mode == 'certificate':
            c.replace(c.consumer.certificate, c.consumer.certificate.read_text() + ' ')
        elif mode == 'authorization':
            path = c.consumer.old.paths['consumer_review']; c.replace(path, path.read_text() + ' ')
        elif mode == 'ultimate_object': c.replace(c.consumer.old.main.fixture.origin / 'FixtureA.vo', 'CHANGED ORIGINAL OBJECT')
        elif mode == 'partial_object': c.replace(c.consumer.old.main.parent / 'FixtureA.vo', 'CHANGED PARTIAL OBJECT')
        elif mode == 'main_object': c.replace(c.consumer.old.main.build / 'FixtureB.vo', 'CHANGED MAIN COMPILER OBJECT')
        elif mode == 'old_source': c.replace(Path(c.consumer.old.main.plan['modules']['FixtureB']['path']), 'CHANGED OLD SOURCE')
        elif mode == 'current_source': c.replace(self.base / 'FixtureD.v', 'CHANGED CURRENT SOURCE')
        elif mode == 'staged_source': c.replace(c.build / 'FixtureD.v', 'CHANGED STAGED SOURCE')
        elif mode == 'tool': c.replace(c.prefix / 'bin/coqc', 'CHANGED SYNTHETIC EXECUTABLE')
        elif mode == 'snapshot':
            path = next((c.build / 'origin-evidence').rglob('*.json')); c.replace(path, path.read_text() + ' ')
        elif mode == 'snapshot_hardlink':
            path = next((c.build / 'origin-evidence').rglob('*.json')); (self.base / 'outside-snapshot').hardlink_to(path)
        elif mode == 'destination_alias':
            path = c.build / 'copies'; target = self.base / 'moved-copies'; path.rename(target); path.symlink_to(target, target_is_directory=True)
        elif mode == 'absent_certificate': c.consumer.certificate.unlink()
        elif mode == 'wrong_plan':
            path = c.consumer.plan_path; c.replace(path, path.read_text() + ' ')
        elif mode == 'relocated_build':
            target = self.base / 'relocated'; c.build.rename(target); c.result = target / candidate.RESULT_NAME
        elif mode == 'wrong_source_review':
            c.source_review = c.consumer.old.paths['consumer_review']
        else: raise AssertionError(mode)
        with self.assertRaises((RuntimeError, FileNotFoundError)): c.audit()

    def test_nonempty_kernel_category_with_rehashed_links(self):
        c = self.case(); c.rehash_command('recursive_kernel', log=GOOD_SUMMARY.replace('Axioms: <none>', 'Axioms: SyntheticUnsafe'))
        with self.assertRaises(RuntimeError): c.audit()

    def test_exact_source_exception_dispatch_remains_frozen(self):
        p = candidate.profile
        exact = p.EXCEPTION
        self.assertEqual(p.compile_policy(exact['module'], exact['source_sha256']), p.runner_policy(45, 512 * 1024 ** 2))
        self.assertEqual(p.compile_policy(exact['module'], '0' * 64), p.runner_policy(45, 384 * 1024 ** 2))
        for name, digest in p.LINUX_PENDING_SOURCE_PINS.items():
            self.assertEqual(p.compile_policy(name, digest), p.runner_policy(45, 1024 ** 3))
            self.assertEqual(p.compile_policy(name, '0' * 64), p.runner_policy(45, 384 * 1024 ** 2))
        self.assertEqual(p.compile_policy('UnrelatedMainModule', exact['source_sha256']), p.runner_policy(300, 12 * 1024 ** 3))

    def test_wrong_new_certificate_is_not_an_origin(self):
        c = self.case()
        with base.audit_readonly(), self.assertRaises(RuntimeError):
            candidate.verify_completed(c.result, *c.anchors, c.prefix, c.result, sha(c.result),
                c.launch, c.launch_sha, c.source_review, candidate.SOURCE_REVIEW_SHA)

    def test_source_guard_refuses_changed_producer_without_execution(self):
        original = candidate.sha
        with patch.object(candidate, 'sha', side_effect=lambda path: '0' * 64 if Path(path) == candidate.PRODUCER else original(path)):
            with self.assertRaisesRegex(RuntimeError, 'dependency changed'): candidate.code_guard()

# Do not rerun the base suite via unittest inheritance.
for _name in dir(base.CompletedAuditTests):
    if _name.startswith('test_'):
        setattr(ExtraTests, _name, None)

for _mode in ('certificate', 'authorization', 'ultimate_object', 'partial_object', 'main_object', 'old_source',
              'current_source', 'staged_source', 'tool', 'snapshot', 'snapshot_hardlink', 'destination_alias',
              'absent_certificate', 'wrong_plan', 'relocated_build', 'wrong_source_review'):
    def make(mode):
        def test(self): self.mutation(mode)
        return test
    setattr(ExtraTests, 'test_' + _mode + '_mutation_rejected', make(_mode))

if __name__ == '__main__':
    unittest.main()
