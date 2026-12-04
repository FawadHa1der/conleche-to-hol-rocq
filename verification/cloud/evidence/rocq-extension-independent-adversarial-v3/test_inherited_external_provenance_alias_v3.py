#!/usr/bin/env python3
"""Independent fake-only regression for inherited external provenance aliases."""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import test_review_rocq_extension_v3 as fixtures

class ExternalProvenanceAliasTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-inherited-provenance-alias-')
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        for target in ('linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
            guard = patch(target, side_effect=AssertionError('real proof/process/lock forbidden'))
            guard.start()
            self.addCleanup(guard.stop)

    def check_format(self, is_partial, change=True):
        class AliasedProvenanceFixture(fixtures.SyntheticFixture):
            def __init__(self, base):
                super().__init__(base)
                retained = base / 'retained-inherited-source-pins.json'
                self.changed_provenance = base / 'changed-inherited-source-pins.json'
                self.pinpath.rename(retained)
                self.changed_provenance.write_text('{}\n')
                self.pinpath.symlink_to(retained)
        with patch.object(fixtures, 'SyntheticFixture', AliasedProvenanceFixture):
            c = fixtures.Case(self.base, partial=is_partial)
        if not change:
            self.assertEqual(c.audit()['status'], 'execution_evidence_verified')
            return
        verifier = fixtures.review.partial if is_partial else fixtures.review.full
        original = verifier.verify_origin
        original_unlink, original_symlink = os.unlink, os.symlink
        calls = 0
        def changing(*args):
            nonlocal calls
            calls += 1
            result = original(*args)
            if calls == 2:
                original_unlink(c.fixture.pinpath)
                original_symlink(c.fixture.changed_provenance, c.fixture.pinpath)
            return result
        with patch.object(verifier, 'verify_origin', side_effect=changing):
            with self.assertRaises(RuntimeError):
                c.audit()

    def test_full_external_inherited_provenance_alias_is_rechecked(self):
        self.check_format(False)

    def test_partial_external_inherited_provenance_alias_is_rechecked(self):
        self.check_format(True)

    def test_full_stable_external_inherited_provenance_alias_is_accepted(self):
        self.check_format(False, change=False)

    def test_partial_stable_external_inherited_provenance_alias_is_accepted(self):
        self.check_format(True, change=False)

if __name__ == '__main__':
    unittest.main(verbosity=2)
