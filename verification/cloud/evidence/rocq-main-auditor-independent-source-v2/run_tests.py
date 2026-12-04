#!/usr/bin/env python3
"""Independent fixture-only rerun: forbid native evidence reads and real processes."""
import contextlib
import datetime
import hashlib
import io
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(CLOUD))


def forbidden(event, args):
    if event == 'open' and isinstance(args[0], (str, bytes)) and '/.proof-native/' in str(args[0]):
        raise AssertionError('actual native evidence access forbidden during independent source review')
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.forkpty', 'os.posix_spawn'):
        raise AssertionError('real process creation forbidden during independent source review')


sys.addaudithook(forbidden)
import test_review_rocq_main_extension as authored
import review_rocq_main_extension as review


class IndependentMainAuditTests(authored.MainAuditTests):
    def test_independent_forged_dependency_adjacency_even_rehashed_refused(self):
        c = self.case()
        ref = review.full.read(c.build / 'dependency-adjacency.json')
        log = Path(ref['receipt']).with_name('command.log')
        text = log.read_text()
        assert 'FixtureC.vo: FixtureC.v FixtureB.vo' in text
        log.write_text(text.replace('FixtureC.vo: FixtureC.v FixtureB.vo', 'FixtureC.vo: FixtureC.v'))
        c.rewrite_command_receipt('coqdep_adjacency', lambda row: None)
        with self.assertRaises(RuntimeError):
            c.audit()

    def test_independent_late_partial_object_change_refused(self):
        c = self.case()
        path = c.parent / 'FixtureA.vo'
        path.chmod(0o644)  # Fixture-only pre-audit setup; bytes and all pins are unchanged.
        original_open = io.open
        def change():
            with original_open(path, 'wb') as stream:
                stream.write(b'SYNTHETIC MUTATION, NEVER A PROOF')
        with self.mutate_after_second_origin(change), self.assertRaisesRegex(RuntimeError, 'evidence changed'):
            c.audit()

    def test_independent_resume_request_field_refused(self):
        c = self.case()
        c.mutate_json(c.request_path, lambda row: row.update(resume=True))
        c.anchors[2] = authored.sha(c.request_path)
        with self.assertRaisesRegex(RuntimeError, 'unsupported resume/options'):
            c.audit()


suite = unittest.TestSuite([
    *[IndependentMainAuditTests(name) for name in (
        'test_independent_forged_dependency_adjacency_even_rehashed_refused',
        'test_independent_late_partial_object_change_refused',
        'test_independent_resume_request_field_refused')]
])
output = io.StringIO()
with contextlib.redirect_stdout(output):
    result = unittest.TextTestRunner(stream=output, verbosity=2).run(suite)
with (HERE / 'tests.log').open('x') as stream:
    stream.write(output.getvalue())
summary = {'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'tests_run': result.testsRun, 'passed': result.wasSuccessful(),
           'failures': len(result.failures), 'errors': len(result.errors),
           'actual_native_evidence_read': False, 'real_process_proof_or_lock_calls': 0,
           'author_tests': 0, 'additional_independent_tests': 3,
           'prior_author_suite': 'all 22 passed in preserved v1; one added mutation test hit fixture mode0444 before this pre-audit fixture correction',
           'tests_log_sha256': hashlib.sha256((HERE / 'tests.log').read_bytes()).hexdigest(),
           'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           'proof_acceptance': False, 'full_port_complete': False}
with (HERE / 'test-result.json').open('x') as stream:
    json.dump(summary, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps(summary, indent=2))
raise SystemExit(0 if result.wasSuccessful() else 1)
