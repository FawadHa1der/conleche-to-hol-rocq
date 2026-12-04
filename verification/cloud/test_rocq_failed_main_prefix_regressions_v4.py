#!/usr/bin/env python3
"""V2 regressions for all three independently reproduced V1 blockers.

All data is synthetic and temporary. A shared completed fake generation makes
the seventeen independently rehashed receipt attacks inexpensive. Every attack
restores the baseline bytes before the next case; none alters frozen V1 files.
Run in isolated Python (-I), explicitly adding the reviewed cloud source path.
"""
import sys
sys.dont_write_bytecode = True

import copy
from contextlib import contextmanager
import json
import os
from pathlib import Path
import stat
import tempfile
import unittest
from unittest.mock import patch

from failed_main_prefix_test_support_v4 import FailedMainFixture, fake_only, readonly, sha
from test_rocq_failed_main_prefix_v4 import Case, C, producer, reviewer

_temporary = _guard = _completed = None
_baseline = {}


def setUpModule():
    global _temporary, _guard, _completed, _baseline
    _temporary = tempfile.TemporaryDirectory(prefix='fake-failed-prefix-v2-regressions-')
    _guard = fake_only()
    _guard.__enter__()
    base = Path(_temporary.name) / 'completed'
    base.mkdir()
    try:
        _completed = Case(base)
        result = _completed.run()
        if result['status'] != 'new_closed_prefix_recursive_kernel_passed':
            raise AssertionError('shared completed fixture failed: ' + result.get('exception', 'unknown'))
        _completed.audit()
        result_path = _completed.build / 'failed-main-prefix-result.json'
        kernel = Path(C.ext.read(result_path)['commands'][-1]['receipt'])
        paths = [result_path, _completed.build / 'preflight.json',
                 _completed.build / 'environment-results/recursive_kernel.json', *kernel.parent.iterdir()]
        _baseline = {path: (path.read_bytes(), stat.S_IMODE(path.stat().st_mode)) for path in paths}
    except BaseException:
        _guard.__exit__(*sys.exc_info())
        _temporary.cleanup()
        raise


def restore_completed():
    if not _baseline:
        return
    result_path = _completed.build / 'failed-main-prefix-result.json'
    original_result = json.loads(_baseline[result_path][0])
    attempt = Path(original_result['commands'][-1]['receipt']).parent
    for path in attempt.iterdir():
        if path not in _baseline:
            path.unlink()
    for path, (data, mode) in _baseline.items():
        path.chmod(0o600)
        path.write_bytes(data)
        path.chmod(mode)


def tearDownModule():
    try:
        restore_completed()
        if _temporary is not None:
            _temporary.cleanup()
    finally:
        if _guard is not None:
            _guard.__exit__(None, None, None)


@contextmanager
def replace_private(build, name, *, symlink=False):
    """Preserve the original inode, so unrelated cases can restore its identity."""
    path = build / name
    retained = build.parent / (build.name + '-' + name + '-retained')
    external = build.parent / (build.name + '-' + name + '-external')
    path.rename(retained)
    try:
        if symlink:
            external.mkdir(mode=0o700)
            path.symlink_to(external, target_is_directory=True)
        else:
            path.mkdir(mode=0o700)
        yield path
    finally:
        if path.is_symlink():
            path.unlink()
        elif path.exists():
            path.rmdir()
        retained.rename(path)
        if external.exists():
            external.rmdir()


class RehashedNewReceiptTests(unittest.TestCase):
    def setUp(self):
        restore_completed()

    def tearDown(self):
        restore_completed()

    def mutate_and_audit(self, change):
        case = _completed
        result_path = case.build / 'failed-main-prefix-result.json'
        result = C.ext.read(result_path)
        receipt_path = Path(result['commands'][-1]['receipt'])
        attempt = receipt_path.parent
        receipt = C.ext.read(receipt_path)
        request = C.ext.read(attempt / 'request.json')
        change(receipt, request, attempt)
        case.fixture.put(attempt / 'request.json', request)
        receipt['evidence_files'] = {path.name: sha(path) for path in attempt.iterdir() if path != receipt_path}
        case.fixture.put(receipt_path, receipt)
        result['commands'][-1]['receipt_sha256'] = sha(receipt_path)
        post_path = case.build / 'environment-results/recursive_kernel.json'
        post = C.ext.read(post_path)
        post['receipt_sha256'] = sha(receipt_path)
        case.fixture.put(post_path, post)
        case.fixture.put(result_path, result)
        return case.audit()

    def test_unchanged_completed_baseline_and_real0700_runtime_directories(self):
        report = _completed.audit()
        preflight = C.ext.read(_completed.build / 'preflight.json')
        for name in ('runtime-home', 'runtime-tmp'):
            path = _completed.build / name
            self.assertFalse(path.is_symlink())
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o700)
            self.assertEqual(list(path.iterdir()), [])
            expected = C.private_directory_record(path, _completed.build)
            self.assertEqual(preflight['private_directories'][name], expected)
            self.assertEqual(report['private_runtime_directory_bindings'][str(path)], expected)


_RECEIPT_ATTACKS = [
    ('new_receipt_schema_boolean', lambda receipt, request, attempt: receipt.update(schema=True), 'new runner primitive schema'),
    ('new_receipt_schema_float', lambda receipt, request, attempt: receipt.update(schema=1.0), 'new runner primitive schema'),
    ('new_request_schema_wrong', lambda receipt, request, attempt: request.update(schema='wrong'), 'new runner primitive schema'),
    ('new_receipt_scope_wrong', lambda receipt, request, attempt: receipt.update(scope='proof accepted'), 'new runner scope'),
    ('new_request_scope_wrong', lambda receipt, request, attempt: request.update(scope='proof accepted'), 'new runner scope'),
    ('new_request_status_completed', lambda receipt, request, attempt: request.update(status='command_passed_not_proof_accepted'), 'new request startup status'),
    ('new_request_exit_boolean', lambda receipt, request, attempt: request.update(exit_code=False), 'initial exit/failure'),
    ('new_request_failure_present', lambda receipt, request, attempt: request.update(failure='unobserved startup failure'), 'initial exit/failure'),
    ('new_receipt_started_mismatch', lambda receipt, request, attempt: receipt.update(started_utc='2099-01-01T00:00:00+00:00'), 'shared.*start'),
    ('new_receipt_missing_schema', lambda receipt, request, attempt: receipt.pop('schema'), 'new runner receipt has unknown or missing fields'),
    ('new_request_unknown_field', lambda receipt, request, attempt: request.update(unapproved_metadata='new field'), 'new runner request has unknown or missing fields'),
    ('new_receipt_unknown_field', lambda receipt, request, attempt: receipt.update(unapproved_metadata='new field'), 'new runner receipt has unknown or missing fields'),
    ('new_extra_raw_evidence', lambda receipt, request, attempt: (attempt / 'unlisted.raw').write_text('extra synthetic raw evidence'), 'exact five new runner raw files'),
    ('request_only_timeout_float', lambda receipt, request, attempt: request['policy'].update(timeout_seconds=3600.0), 'policy'),
    ('request_only_rss_float', lambda receipt, request, attempt: request['policy'].update(rss_cap_bytes=float(16 * C.GIB)), 'policy'),
    ('paired_timeout_float', lambda receipt, request, attempt: (receipt['policy'].update(timeout_seconds=3600.0), request['policy'].update(timeout_seconds=3600.0)), 'policy'),
    ('terminal_duration_over_cap', lambda receipt, request, attempt: receipt.update(elapsed_seconds=3601.0), 'duration|terminal|elapsed'),
]


def _receipt_test(change, message):
    def test(self):
        with self.assertRaisesRegex(RuntimeError, message):
            self.mutate_and_audit(change)
    return test


for _name, _change, _message in _RECEIPT_ATTACKS:
    setattr(RehashedNewReceiptTests, 'test_' + _name, _receipt_test(_change, _message))


class LiteralLaunchAliasTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = Path(_temporary.name) / 'launch-aliases'
        cls.base.mkdir()
        cls.fixture = FailedMainFixture(cls.base)
        launch = C.ext.read(cls.fixture.launch_path)
        cls.targets = {
            '--plan': cls.fixture.plan_path,
            '--source-pins': cls.fixture.pins_path,
            '--partial-result': cls.fixture.partial_result,
            '--prefix': cls.fixture.prefix,
            '--build': cls.fixture.build,
            '--source-root': cls.base,
        }
        cls.aliases, cls.alternates = {}, {}
        for option, target in cls.targets.items():
            stem = option.removeprefix('--')
            alias, alternate = cls.base / (stem + '-alias'), cls.base / (stem + '-alternate')
            alias.symlink_to(target, target_is_directory=target.is_dir())
            if target.is_dir():
                alternate.mkdir()
            else:
                alternate.write_bytes(target.read_bytes())
            launch['command_argv'][launch['command_argv'].index(option) + 1] = str(alias)
            cls.aliases[option], cls.alternates[option] = alias, alternate
        cls.fixture.put(cls.fixture.launch_path, launch)
        cls.fixture.rearchive()

    def test_unchanged_original_literal_launch_aliases_are_retained(self):
        with readonly():
            _, audit = C.verify_failed_origin(self.fixture.spec)
        for path in self.aliases.values():
            self.assertIn(str(path), audit.bindings)

    def retarget(self, option):
        alias, target, alternate = self.aliases[option], self.targets[option], self.alternates[option]
        original = C.old.verify_origin
        unlink, symlink = os.unlink, os.symlink
        state = {'calls': 0, 'injected': False}
        def callback(*args, **kwargs):
            value = original(*args, **kwargs)
            state['calls'] += 1
            if state['calls'] == 2:
                unlink(alias)
                symlink(alternate, alias, target_is_directory=alternate.is_dir())
                state['injected'] = True
            return value
        try:
            with patch.object(C.old, 'verify_origin', side_effect=callback), readonly():
                with self.assertRaisesRegex(RuntimeError, 'path binding changed'):
                    C.verify_failed_origin(self.fixture.spec)
            self.assertTrue(state['injected'])
        finally:
            if state['injected']:
                unlink(alias)
                symlink(target, alias, target_is_directory=target.is_dir())


def _alias_test(option):
    return lambda self: self.retarget(option)


for _option in ('--plan', '--source-pins', '--partial-result', '--prefix', '--build', '--source-root'):
    setattr(LiteralLaunchAliasTests, 'test_late_' + _option[2:].replace('-', '_') + '_alias_retarget_rejected', _alias_test(_option))


class PrivateDirectoryPredicateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='fake-private-runtime-v2-')
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.build = self.base / 'build'
        self.build.mkdir()
        for name in ('runtime-home', 'runtime-tmp'):
            (self.build / name).mkdir(mode=0o700)

    def test_nonlocal_same_named_real_directories_are_rejected(self):
        for name in ('runtime-home', 'runtime-tmp'):
            outside = self.base / name
            outside.mkdir(mode=0o700)
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'build-local'):
                C.private_directory_record(outside, self.build)

    def test_private_directory_symlinks_to_external_empty0700_are_rejected(self):
        for name in ('runtime-home', 'runtime-tmp'):
            with self.subTest(name=name), replace_private(self.build, name, symlink=True):
                with self.assertRaisesRegex(RuntimeError, 'real canonical build-local'):
                    C.private_directory_record(self.build / name, self.build)

    def test_ancestor_build_alias_is_not_a_canonical_private_path(self):
        alias = self.base / 'build-alias'
        alias.symlink_to(self.build, target_is_directory=True)
        for name in ('runtime-home', 'runtime-tmp'):
            with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, 'real canonical build-local'):
                C.private_directory_record(alias / name, alias)

    def test_wrong_permissions_owner_or_nonempty_private_directory_are_rejected(self):
        for name in ('runtime-home', 'runtime-tmp'):
            path = self.build / name
            with self.subTest(name=name):
                path.chmod(0o755)
                with self.assertRaises(RuntimeError):
                    C.private_directory_record(path, self.build)
                path.chmod(0o700)
                with patch.object(C.os, 'getuid', return_value=path.stat().st_uid + 1):
                    with self.assertRaises(RuntimeError):
                        C.private_directory_record(path, self.build)
                (path / 'unexpected').write_text('fake private configuration')
                with self.assertRaises(RuntimeError):
                    C.private_directory_record(path, self.build)
                (path / 'unexpected').unlink()

    def test_retained_private_leaf_identity_rejects_same_mode_empty_replacement(self):
        for name in ('runtime-home', 'runtime-tmp'):
            audit = C.Audit()
            audit.private_directory(self.build / name, self.build)
            with self.subTest(name=name), replace_private(self.build, name):
                with self.assertRaises(RuntimeError):
                    audit.check_bindings()
            audit.check_bindings()

    def test_legitimate_temporary_file_create_remove_preserves_private_identity(self):
        for name in ('runtime-home', 'runtime-tmp'):
            path = self.build / name
            audit = C.Audit()
            audit.private_directory(path, self.build)
            before = C.private_directory_record(path, self.build)
            scratch = path / 'scratch'
            scratch.write_text('temporary fake scratch')
            scratch.unlink()
            self.assertEqual(C.private_directory_record(path, self.build), before)
            audit.check_bindings()


class CompletedPrivateDirectoryTests(unittest.TestCase):
    def setUp(self):
        restore_completed()

    def tearDown(self):
        restore_completed()

    def test_auditor_rejects_both_external_private_directory_aliases(self):
        for name in ('runtime-home', 'runtime-tmp'):
            with self.subTest(name=name), replace_private(_completed.build, name, symlink=True):
                with self.assertRaisesRegex(RuntimeError, 'private runtime directory'):
                    _completed.audit()

    def test_preflight_binds_both_private_directory_identities(self):
        path = _completed.build / 'preflight.json'
        for name in ('runtime-home', 'runtime-tmp'):
            restore_completed()
            row = C.ext.read(path)
            row['private_directories'][name]['inode'] += 1
            _completed.fixture.put(path, row)
            with self.subTest(name=name), readonly():
                with self.assertRaisesRegex(RuntimeError, 'complete prepared preflight'):
                    C.verify_prepared(_completed.build, _completed.request_sha, sha(path), producer.SELF_SHA)

    def test_auditor_final_source_callback_detects_both_new_private_inodes(self):
        for name in ('runtime-home', 'runtime-tmp'):
            path = _completed.build / name
            retained = _completed.build.parent / (name + '-late-retained')
            rename, mkdir, rmdir = os.rename, os.mkdir, os.rmdir
            original = reviewer.code_guard
            state = {'calls': 0, 'injected': False}
            def callback():
                original()
                state['calls'] += 1
                if state['calls'] == 2:
                    rename(path, retained)
                    mkdir(path, 0o700)
                    state['injected'] = True
            try:
                with self.subTest(name=name), patch.object(reviewer, 'code_guard', side_effect=callback):
                    with self.assertRaises(RuntimeError):
                        _completed.audit()
                self.assertTrue(state['injected'])
            finally:
                if state['injected']:
                    rmdir(path)
                    rename(retained, path)


class ProducerPrivateDirectoryTests(unittest.TestCase):
    def case(self, name):
        base = Path(_temporary.name) / name
        base.mkdir()
        return Case(base)

    def test_execute_rejects_both_private_aliases_before_any_runner_call(self):
        case = self.case('prepared-private-entry')
        for name in ('runtime-home', 'runtime-tmp'):
            with self.subTest(name=name), replace_private(case.build, name, symlink=True):
                with self.assertRaisesRegex(RuntimeError, 'private runtime directory'):
                    case.run()
            self.assertEqual(case.calls, [])

    def test_terminal_private_identity_change_refuses_both_producer_results(self):
        for name in ('runtime-home', 'runtime-tmp'):
            case = self.case('late-producer-' + name)
            state = {'complete': False, 'injected': False}
            original_verify, original_guard = C.verify_commands, producer.code_guard
            def verified(*args, **kwargs):
                value = original_verify(*args, **kwargs)
                state['complete'] = True
                return value
            def guarded():
                original_guard()
                if state['complete'] and not state['injected']:
                    path = case.build / name
                    path.rename(case.build.parent / (name + '-retained'))
                    path.mkdir(mode=0o700)
                    state['injected'] = True
            with self.subTest(name=name), patch.object(C, 'verify_commands', side_effect=verified), patch.object(producer, 'code_guard', side_effect=guarded):
                result = case.run()
                self.assertEqual(result['status'], 'not_passed')
                self.assertTrue(state['injected'])
                self.assertEqual([row[0] for row in case.calls], list(C.ROLES))


if __name__ == '__main__':
    unittest.main(verbosity=2)
