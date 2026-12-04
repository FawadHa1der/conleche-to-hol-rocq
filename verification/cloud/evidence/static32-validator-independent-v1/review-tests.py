#!/usr/bin/env python3
"""Independent fake-only static32 review; preserve late-mutation diagnostic."""
import sys
sys.dont_write_bytecode = True
import contextlib
import copy
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch
C = Path(__file__).resolve().parents[2]
E = Path(__file__).resolve().parent
sys.path.insert(0, str(C))
def deny_native(event, args):
    if event == 'open' and args and isinstance(args[0], (str, bytes)):
        p = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if str(Path(p).absolute()).startswith('/workspace/.proof-native/'):
            raise AssertionError('actual native evidence forbidden')
sys.addaudithook(deny_native)
import test_review_hol_static32 as tests
import review_hol_static32 as review
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
expected = {
    'review_hol_static32.py': '010a500d70242e67695bc348cd8d7f40924651b8e31f0b7d40084c7b3d2cfb0f',
    'test_review_hol_static32.py': '82e74cbda439c56bb81c7905339cdac9ce3771cd0eded00d4742b24bba68d0eb',
    'rebuild_hol_static32.py': '14a6cdb9e1c90d07eb51cb0bcb5389f8152d3ac2b803772d0cf155b8ae290445',
    'hol_evidence.py': 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa',
    'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}
for name, h in expected.items():
    assert sha(C / name) == h
diagnostics = []
class Independent(unittest.TestCase):
    def fixture(self):
        f = tests.IsolatedEvidenceTests('test_complete_isolated_command_evidence')
        f.setUp()
        self.addCleanup(f.doCleanups)
        return f

    def test_late_cached_source_object_and_executable_mutation_is_currently_accepted(self):
        for field in ('source', 'output', 'exe'):
            f = self.fixture()
            cache = {}
            review.verify_step(f.entry, f.expected, f.root, f.growing, cache)
            path = getattr(f, field)
            old = sha(path)
            path.write_text('late altered '+field)
            assert sha(path) != old
            # All recorded hashes intentionally stay original. A fresh check rejects.
            with self.assertRaises(ValueError):
                review.verify_step(f.entry, f.expected, f.root, f.growing, {})
            # The actual cross-command shared cache bypasses the current bytes.
            receipt = review.verify_step(f.entry, f.expected, f.root, f.growing, cache)
            self.assertEqual(receipt['status'], 'command_passed_not_proof_accepted')
            diagnostics.append({'field': field, 'cached_late_change_accepted': True,
                                'same_receipt_fresh_check_rejected': True})

    def test_parent_memory_high_bounds_headroom(self):
        f = self.fixture()
        gib = 1024**3
        for memory in (f.memory, f.samples[0]['memory'], f.final):
            memory['cgroups'].append({'path': '/sys/fs/cgroup/parent', 'usage_bytes': 5*gib,
                'limits_bytes': {'memory.max': 64*gib, 'memory.high': 15*gib},
                'events': {'oom': 0, 'oom_kill': 0}})
            memory['effective_headroom_bytes'] = 10*gib
        f.receipt['minimum_headroom_bytes'] = 10*gib
        f.save()
        f.verify()
        f.samples[0]['memory']['cgroups'][1]['usage_bytes'] += 1
        f.save()
        with self.assertRaises(ValueError):
            f.verify()

    def test_oom_change_in_live_sample_rejected_with_unchanged_final(self):
        f = self.fixture()
        f.samples[0]['memory']['cgroups'][0]['events']['oom'] += 1
        f.reject_semantic_mutation()

suite = unittest.defaultTestLoader.loadTestsFromNames(['test_review_hol_static32', 'test_hol_static32'])
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(Independent))
with contextlib.ExitStack() as guard:
    for obj, attr in ((subprocess, 'Popen'), (fcntl, 'flock'), (review.linux_job, 'run')):
        guard.enter_context(patch.object(obj, attr, side_effect=AssertionError('no proof process or lock')))
    with (E / 'tests.log').open('x') as log:
        result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
assert all(sha(C / n) == h for n, h in expected.items())
report = {'tests': result.testsRun, 'failures': len(result.failures), 'errors': len(result.errors),
    'author_tests': 46, 'independent_tests': 3, 'sources_sha256': expected,
    'script_sha256': sha(__file__), 'test_log_sha256': sha(E / 'tests.log'),
    'late_mutation_diagnostics': diagnostics,
    'status': 'source_blocker_reproduced' if diagnostics else 'no_diagnostic',
    'actual_proof_tools_or_locks_or_native_evidence_reads': False,
    'proof_acceptance': False, 'full_port_complete': False}
with (E / 'diagnostic.json').open('x') as out:
    json.dump(report, out, indent=2);out.write('\n')
print(json.dumps({k: report[k] for k in ('tests', 'failures', 'errors', 'status', 'late_mutation_diagnostics')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
