#!/usr/bin/env python3
"""Independent source-bound review; temporary synthetic fixtures only."""
import sys
sys.dont_write_bytecode = True
import ast
import contextlib
import datetime
import hashlib
import json
import os
from pathlib import Path
import time
import unittest
from unittest.mock import patch

C = Path(__file__).resolve().parents[2]
E = Path(__file__).resolve().parent
sys.path.insert(0, str(C))

def deny_native(event, args):
    if event in ('open', 'os.listdir', 'os.scandir') and args and isinstance(args[0], (str, bytes)):
        if Path(os.fsdecode(args[0])).absolute().is_relative_to('/workspace/.proof-native'):
            raise AssertionError('actual Main/native access forbidden')
sys.addaudithook(deny_native)

import test_review_rocq_main_certified_v3 as base
import test_review_rocq_main_certified_v3_extra as extra
candidate = base.candidate

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def need(value, why):
    if not value:
        raise RuntimeError(why)

freeze = C / 'evidence/main-certified-completed-auditor-source-v3/source-freeze.json'
need(sha(freeze) == '64b162029784770f13ec0959f81413316fde40689ea749596708f08601f2b4ae', 'freeze changed')
frozen = json.loads(freeze.read_text())
checked = {str(freeze): sha(freeze)}
for path, row in frozen['files'].items():
    for name in (path, row['snapshot']):
        need(sha(name) == row['sha256'], 'candidate or frozen snapshot changed')
        checked[name] = row['sha256']
for name, digest in frozen['unchanged_helpers'].items():
    need(sha(C / name) == digest, 'helper changed')
    checked[str(C / name)] = digest
for key in ('consumer_root_review', 'design'):
    row = frozen[key]
    need(sha(row['path']) == row['sha256'], 'frozen proposal or source review changed')
    checked[row['path']] = row['sha256']

source = (C / 'review_rocq_main_certified_v3.py').read_text()
tree = ast.parse(source)
imports = [node for node in ast.walk(tree) if isinstance(node, (ast.Import, ast.ImportFrom))]
need(not any('rocq_extend_main_certified_v3' in ast.dump(node) for node in imports), 'producer imported')
calls = [node for node in ast.walk(tree) if isinstance(node, ast.Call)]
for node in calls:
    name = ast.unparse(node.func)
    need(name not in ('issuer.issue', 'ext.copy_checked', 'ext.snapshot_origin', 'linux_job.run', 'subprocess.run', 'subprocess.Popen', 'fcntl.flock'), 'mutating operation in auditor')
verify = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'verify_completed')
need(sum(isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'Observation' for node in ast.walk(verify)) == 1, 'multiple completed observers')
need("second = reconstruct(audit, anchors, prefix)" in source and "first = reconstruct(audit, anchors, prefix)" in source, 'two passes do not share observer')
need("code_guard()\n    audit.recheck()\n    # No provenance/code/hash/identity callback follows the final anchored scan.\n    issuer.supported_prefix_topology(prefix, library)\n    return" in source, 'final guard order changed')

observations = []

class IndependentBoundaries(base.CompletedAuditTests):
    def boundary(self, mode):
        c = self.case()
        check = candidate.review.check_receipt
        recheck = candidate.Observation.recheck
        reconstruct = candidate.reconstruct
        kernel_observers = []
        passes = 0
        inserted = False
        def checked(observer, ref, argv, build, *args, **kwargs):
            result = check(observer, ref, argv, build, *args, **kwargs)
            if Path(build) == c.build and Path(argv[0]).name == 'coqchk':
                for row in base.producer.ext.read(c.result)['commands']:
                    receipt = Path(row['receipt'])
                    raw = base.producer.ext.read(receipt)
                    for name in ('receipt.json', *raw['evidence_files']):
                        self.assertIn(str(receipt.parent / name), observer.metadata)
                        self.assertIn(str(receipt.parent / name), observer.owned)
                kernel_observers.append(observer)
            return result
        def mutate():
            nonlocal inserted
            rows = base.producer.ext.read(c.result)['commands']
            if mode in ('compiler_log', 'kernel_log', 'kernel_samples', 'extra_kernel_raw'):
                label = 'compile_FixtureD' if mode == 'compiler_log' else 'recursive_kernel'
                attempt = Path(next(row['receipt'] for row in rows if row['label'] == label)).parent
                if mode == 'extra_kernel_raw':
                    with base.WRITE_OPEN(attempt / 'unexpected.raw', 'w') as stream: stream.write('SYNTHETIC EXTRA RAW')
                else:
                    path = attempt / ('samples.jsonl' if mode == 'kernel_samples' else 'command.log')
                    c.replace(path, path.read_text() + '\nSYNTHETIC LATE MUTATION\n')
            elif mode == 'extra_attempt':
                base.MKDIR(c.build / 'evidence/unexpected-attempt')
            elif mode in ('prefix_alias', 'prefix_file'):
                c.add_prefix(mode == 'prefix_alias')
            elif mode == 'same_byte_snapshot_inode':
                path = next((c.build / 'origin-evidence').rglob('*.json'))
                content = path.read_bytes()
                base.UNLINK(path)
                with base.WRITE_OPEN(path, 'wb') as stream: stream.write(content)
            else:
                raise AssertionError(mode)
            inserted = True
        def reconstructed(*args, **kwargs):
            nonlocal passes
            result = reconstruct(*args, **kwargs)
            passes += 1
            if passes == 2 and mode not in ('prefix_alias', 'prefix_file'):
                mutate()
            return result
        def rechecked(observer):
            result = recheck(observer)
            if passes == 2 and mode in ('prefix_alias', 'prefix_file'):
                mutate()
            return result
        with patch.object(candidate.review, 'check_receipt', side_effect=checked), patch.object(candidate, 'reconstruct', side_effect=reconstructed), patch.object(candidate.Observation, 'recheck', new=rechecked):
            with self.assertRaises(RuntimeError) as caught:
                c.audit()
        self.assertTrue(inserted)
        self.assertEqual(passes, 2)
        self.assertEqual(len(kernel_observers), 2)
        self.assertIs(kernel_observers[0], kernel_observers[1])
        observations.append({'case': mode, 'rejected': True, 'reason': str(caught.exception), 'same_two_pass_observer_contains_all_command_raw_and_owned_identities': True})

for name in dir(base.CompletedAuditTests):
    if name.startswith('test_'):
        setattr(IndependentBoundaries, name, None)
for mode in ('compiler_log', 'kernel_log', 'kernel_samples', 'extra_kernel_raw', 'extra_attempt', 'prefix_alias', 'prefix_file', 'same_byte_snapshot_inode'):
    def make(kind):
        def test(self): self.boundary(kind)
        return test
    setattr(IndependentBoundaries, 'test_' + mode, make(mode))

suite = unittest.TestSuite()
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(IndependentBoundaries))
for name in ('test_complete_mixed_both_lineages_readonly_exact_anchors', 'test_all_reused_still_requires_complete_kernel', 'test_changed_source_invalidates_transitive_dependents', 'test_internally_rehashed_wrong_resource_policy', 'test_reviewed_launch_rejects_unknown_duplicate_reordered_targets_and_wrong_authorization'):
    suite.addTest(base.CompletedAuditTests(name))
for name in ('test_nonempty_kernel_category_with_rehashed_links', 'test_exact_source_exception_dispatch_remains_frozen'):
    suite.addTest(extra.ExtraTests(name))

started = time.monotonic()
with (E / 'tests.log').open('x') as stream:
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
elapsed = time.monotonic() - started
for path, digest in checked.items():
    need(sha(path) == digest, 'frozen source changed during tests')
report = {'schema': 'independent_certified_main_completed_auditor_fake_regressions_v3',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'tests_run': result.testsRun, 'successful': result.wasSuccessful(), 'seconds': elapsed,
    'failures': [(str(test), message) for test, message in result.failures],
    'errors': [(str(test), message) for test, message in result.errors],
    'independent_boundaries': observations, 'preserved_source_sha256': checked,
    'source_review_script_sha256': sha(__file__), 'test_log_sha256': sha(E / 'tests.log'),
    'actual_evidence_accessed': False, 'actual_certificate_issued': False,
    'actual_launch_authorized': False, 'compiler_or_kernel_executed': False,
    'proof_lock_acquired': False, 'proof_acceptance': False, 'full_port_complete': False}
with (E / 'results.json').open('x') as stream:
    json.dump(report, stream, sort_keys=True, indent=2); stream.write('\n')
print(json.dumps({'successful': result.wasSuccessful(), 'tests_run': result.testsRun,
                  'seconds': elapsed, 'results': str(E / 'results.json'), 'sha256': sha(E / 'results.json')}), flush=True)
raise SystemExit(0 if result.wasSuccessful() else 1)
