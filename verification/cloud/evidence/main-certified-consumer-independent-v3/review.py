#!/usr/bin/env python3
"""Independent frozen consumer review with temporary synthetic fixtures only."""
import sys
sys.dont_write_bytecode = True
import ast
import contextlib
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

C = Path(__file__).resolve().parents[2]
E = Path(__file__).resolve().parent
sys.path.insert(0, str(C))

def native_guard(event, args):
    if event in ('open', 'os.listdir', 'os.scandir') and args and isinstance(args[0], (str, bytes)):
        if Path(os.fsdecode(args[0])).absolute().is_relative_to('/workspace/.proof-native'):
            raise AssertionError('actual Main/native evidence access forbidden')

sys.addaudithook(native_guard)
import rocq_extend_main_certified_v3 as candidate
from test_rocq_extend_main_certified_v3 import ConsumerCase, ConsumerTests
from test_rocq_extend_main_certified_v3_late import LateTests

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def need(ok, why):
    if not ok:
        raise RuntimeError(why)

freeze = C / 'evidence/main-certified-consumer-source-v3/source-freeze.json'
need(sha(freeze) == '382066dffbcf0f20715c5af42fd494e31dd43a191f3a2dbe92025061e6ab029d', 'freeze changed')
frozen = json.loads(freeze.read_text())
checked = {str(freeze): sha(freeze)}
for row in frozen['files'].values():
    for field in ('path', 'snapshot'):
        need(sha(row[field]) == row['sha256'], 'source/snapshot changed')
        checked[row[field]] = row['sha256']
for name, digest in frozen['pinned_helpers'].items():
    need(sha(C / name) == digest, 'pinned helper changed')
    checked[str(C / name)] = digest
for row in [frozen['source_diff'], *frozen['reviewed_issuer_and_preserved_rejection'].values()]:
    need(sha(row['path']) == row['sha256'], 'preserved review/diff changed')
    checked[row['path']] = row['sha256']
for name, digest in {
    'rocq_extend_main_certified_v1.py': '7171a8be0c6d8cf91900eda9e0f98af9e915b10d548d5fe25daae126366d989e',
    'rocq_extend_main_certified_v2.py': '03b350e7ca8cbdfe8a456a44847222f57db2cb43ecfbc548b67a3914161963ce',
    'evidence/main-certified-consumer-independent-v2/final-kernel-evidence-diagnostic.py': '398de3c7d4b81ebeb2ee5738b508724012a1d759d0162a43f5ffff7504156dbb',
    'evidence/main-certified-consumer-independent-v2/initial-prefix-alias-diagnostic.py': 'e3c903fd8cc33156a58bc7321fb92e99496eb0e63ff5dabc7e148e68bddd7ab9',
}.items():
    need(sha(C / name) == digest, 'old source/diagnostic changed')
    checked[str(C / name)] = digest

def functions(path):
    text = Path(path).read_text()
    text = text.replace('rocq_certified_main_extension_linux_profile_v3', 'rocq_certified_main_extension_linux_profile_v2')
    return {n.name: n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef)}

before = functions(C / 'rocq_extend_main_certified_v2.py')
after = functions(C / 'rocq_extend_main_certified_v3.py')
need(set(before) == set(after), 'function set changed')
changed = [name for name in before if ast.dump(before[name], include_attributes=False) != ast.dump(after[name], include_attributes=False)]
need(set(changed) == {'verify_origin', 'run'}, 'unexpected changed function AST')
run = after['run']
calls = [n for n in ast.walk(run) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr == 'check_receipt']
need(any(isinstance(n.args[0], ast.Name) and n.args[0].id == 'completed_closure' for n in calls), 'kernel not in retained observer')
need(not any(isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'audit' for t in n.targets) for n in run.body), 'kernel-local observer returned')
source = (C / 'rocq_extend_main_certified_v3.py').read_text()
need("completed_closure.recheck()\n        issuer.supported_prefix_topology(prefix, origin['payload']['library_sha256'])\n        result.update" in source, 'terminal publication guard order')

observations = []

class IndependentBoundaries(unittest.TestCase):
    def case(self):
        temporary = tempfile.TemporaryDirectory(prefix='independent-consumer-v3-')
        self.addCleanup(temporary.cleanup)
        return ConsumerCase(Path(temporary.name))

    def failed_result(self, c):
        row = candidate.ext.read(c.build / candidate.RESULT_NAME)
        self.assertEqual(row['status'], 'not_passed')
        for flag in ('proof_acceptance', 'full_port_complete', 'usable_as_origin'):
            self.assertIs(row[flag], False)

    def old_closure(self, mode):
        c = self.case()
        original = candidate.review.check_receipt
        calls = 0
        injected = False
        def checked_receipt(audit, ref, command, cwd, *args, **kwargs):
            nonlocal calls, injected
            result = original(audit, ref, command, cwd, *args, **kwargs)
            if Path(cwd) == c.build and Path(command[0]).name == 'coqchk':
                calls += 1
                if calls == 2:
                    if mode == 'compiler_log':
                        marker = candidate.ext.read(c.build / 'compiled/FixtureD.json')
                        log = Path(marker['receipt']).parent / 'command.log'
                        log.write_bytes(log.read_bytes() + b'PERSISTENT LATE SYNTHETIC TAMPER\n')
                    else:
                        (c.build / 'evidence/unlisted-late-attempt').mkdir()
                    injected = True
            return result
        with patch.object(candidate.review, 'check_receipt', side_effect=checked_receipt), self.assertRaises(RuntimeError):
            c.run()
        self.assertTrue(injected)
        self.assertEqual(calls, 2)
        self.failed_result(c)
        observations.append({'case': 'original_v1_' + mode, 'rejected': True, 'not_passed_preserved': True})

    def test_original_v1_compiler_log(self): self.old_closure('compiler_log')
    def test_original_v1_unexpected_attempt(self): self.old_closure('unexpected_attempt')

    def prefix_change(self, c, kind):
        if kind == 'alias':
            outside = c.base / 'unlisted-library-directory'
            outside.mkdir()
            (outside / 'Unlisted.cmi').write_bytes(b'UNLISTED SYNTHETIC TOOLCHAIN FILE\n')
            (c.old.main.prefix / 'lib/unlisted-directory-alias').symlink_to(outside, target_is_directory=True)
        else:
            (c.old.main.prefix / 'lib/unlisted-late.cmi').write_text('UNLISTED SYNTHETIC LIBRARY\n')

    def kernel_tail(self, mode):
        c = self.case()
        original_check = candidate.review.check_receipt
        original_recheck = candidate.review.Audit.recheck
        calls = 0
        selected = None
        attempt = None
        rechecks = 0
        injected = False
        covered = []
        def receipt(audit, ref, command, cwd, *args, **kwargs):
            nonlocal calls, selected, attempt, covered
            result = original_check(audit, ref, command, cwd, *args, **kwargs)
            if Path(cwd) == c.build and Path(command[0]).name == 'coqchk':
                calls += 1
                if calls == 2:
                    selected, attempt = audit, Path(ref['receipt']).parent
                    record = candidate.ext.read(attempt / 'receipt.json')
                    covered = ['receipt.json', *record['evidence_files']]
                    for name in covered:
                        self.assertIn(str(attempt / name), audit.metadata)
                    for marker in (c.build / 'compiled/FixtureD.json', c.build / 'coqdep.json', c.build / 'dependency-adjacency.json'):
                        row = candidate.ext.read(marker)
                        self.assertIn(str(Path(row['receipt']).parent / 'command.log'), audit.metadata)
                    self.assertTrue(any(Path(root) == attempt and pattern == '*' for root, pattern, expected, dirs in audit.file_sets))
                    self.assertTrue(any(Path(root) == c.build / 'evidence' and dirs for root, pattern, expected, dirs in audit.file_sets))
            return result
        def recheck(audit):
            nonlocal rechecks, injected
            result = original_recheck(audit)
            if audit is selected:
                rechecks += 1
                trigger = 2 if mode.startswith('prefix_') else 1
                if rechecks == trigger:
                    if mode.startswith('prefix_'):
                        self.prefix_change(c, mode.removeprefix('prefix_'))
                    elif mode == 'kernel_log':
                        log = attempt / 'command.log'
                        log.write_bytes(log.read_bytes() + b'PERSISTENT LATE KERNEL LOG TAMPER\n')
                    else:
                        (attempt / 'unlisted-late-raw-evidence.txt').write_text('UNLISTED SYNTHETIC RAW FILE\n')
                    injected = True
            return result
        with patch.object(candidate.review, 'check_receipt', side_effect=receipt), \
                patch.object(candidate.review.Audit, 'recheck', new=recheck), self.assertRaises(RuntimeError):
            c.run()
        self.assertEqual(calls, 2)
        self.assertTrue(injected)
        self.failed_result(c)
        observations.append({'case': mode, 'rejected': True, 'same_audit_covers_all_kernel_raw_and_prior_commands': True,
                             'kernel_raw_names': covered, 'completed_audit_rechecks': rechecks, 'not_passed_preserved': True})

    def test_original_v2_kernel_log(self): self.kernel_tail('kernel_log')
    def test_original_v2_kernel_extra_raw(self): self.kernel_tail('kernel_extra_raw')
    def test_final_prefix_alias(self): self.kernel_tail('prefix_alias')
    def test_final_prefix_file(self): self.kernel_tail('prefix_file')

    def test_original_v2_initial_prefix_alias(self):
        c = self.case()
        certificate = sha(c.certificate)
        inventory = candidate.ext.fresh.libraries(c.old.main.prefix)
        self.prefix_change(c, 'alias')
        self.assertEqual(candidate.ext.fresh.libraries(c.old.main.prefix), inventory)
        with self.assertRaisesRegex(RuntimeError, 'nested toolchain directory alias'):
            c.run()
        self.assertEqual(sha(c.certificate), certificate)
        self.assertFalse(c.build.exists())
        self.assertFalse(c.calls)
        observations.append({'case': 'original_v2_initial_prefix_alias', 'rejected_before_destination': True,
                             'certificate_unchanged': True, 'old_rglob_inventory_still_unchanged': True,
                             'origin_baseline_not_reseeded': True})

base_cases = [
    'test_mixed_compile_copy_preserves_both_complete_origins_and_fixed_resources',
    'test_all_reused_still_runs_whole_target_kernel',
    'test_changed_source_invalidates_all_transitive_dependents',
    'test_fixed_historical_exact_source_profiles_are_delegated_unchanged',
]
suite = unittest.TestSuite(ConsumerTests(name) for name in base_cases)
suite.addTest(LateTests('test_old_issuer_v2_certificate_is_not_an_adapter_input'))
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(IndependentBoundaries))
started = time.monotonic()
with contextlib.ExitStack() as guards:
    for obj, name in ((subprocess, 'Popen'), (subprocess, 'run'), (os, 'system'), (fcntl, 'flock')):
        guards.enter_context(patch.object(obj, name, side_effect=AssertionError('real process/proof/lock forbidden')))
    guards.enter_context(patch('linux_job.run', side_effect=AssertionError('real runner forbidden')))
    with (E / 'tests.log').open('x') as output:
        result = unittest.TextTestRunner(stream=output, verbosity=2).run(suite)
for path, digest in checked.items():
    need(sha(path) == digest, 'frozen source/evidence changed during tests')
report = {'schema': 'certified_main_consumer_v3_independent_fake_review_v1',
          'status': 'pass' if result.wasSuccessful() else 'failed',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'tests': result.testsRun, 'elapsed_seconds': time.monotonic() - started,
          'errors': len(result.errors), 'failures': len(result.failures),
          'original_counterexample_and_terminal_outcomes': observations,
          'selected_positive_cases': base_cases, 'old_issuer_v2_refused': True,
          'changed_function_asts_after_version_normalization': changed,
          'unchanged_function_asts': len(before) - len(changed),
          'source_sha256': checked, 'script_sha256': sha(__file__), 'log_sha256': sha(E / 'tests.log'),
          'actual_main_or_prefix_accessed': False, 'actual_certificate_issued': False,
          'actual_consumer_authorization_created': False, 'actual_future_build_prepared': False,
          'compiler_or_kernel_executed': False, 'proof_lock_acquired': False,
          'temporary_fake_fixtures_only': True, 'proof_acceptance': False, 'full_port_complete': False}
with (E / 'results.json').open('x') as output:
    json.dump(report, output, indent=2)
    output.write('\n')
print(json.dumps({k: report[k] for k in ('status', 'tests', 'elapsed_seconds', 'errors', 'failures')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
