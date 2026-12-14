"""Source/policy checks only: no compiler, kernel, or historical driver execution."""
import ast
import contextlib
import io
import json
from pathlib import Path
import re
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import rocq_fresh_v2 as fresh

CLOUD = Path(__file__).resolve().parent


def old_policy():
    """Evaluate only the original policy constants/functions, without imports."""
    tree = ast.parse((CLOUD / 'rocq_extend_partial_v3.py').read_text())
    constants = {'EXCEPTION', 'LINUX_PENDING_SOURCE_PINS', 'PROFILE'}
    functions = {'runner_policy', 'compile_policy', 'resource_contract'}
    selected = [node for node in tree.body if
                isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id in constants
                or isinstance(node, ast.FunctionDef) and node.name in functions]
    def anchor(value):
        if not isinstance(value, str) or not re.fullmatch(r'[0-9a-f]{64}', value):
            raise RuntimeError('invalid digest')
    scope = {'linux_job': SimpleNamespace(GIB=fresh.GIB),
             'partial': SimpleNamespace(anchor=anchor),
             'ext': SimpleNamespace(fresh=SimpleNamespace(PUSH=fresh.PUSH, WRITER=fresh.WRITER))}
    exec(compile(ast.Module(body=selected, type_ignores=[]), '<pure original policy>', 'exec'), scope)
    return scope


class FreshPolicyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = old_policy()
        cls.plan = json.loads((CLOUD / 'persistent-string-promotion-linux-dependencies-v8.json').read_text())

    def test_all_694_exact_and_mismatching_source_hashes(self):
        self.assertEqual(len(self.plan['modules']), 694)
        for name, entry in self.plan['modules'].items():
            digest = entry['sha256']
            changed = ('0' if digest[0] != '0' else '1') + digest[1:]
            for value in (digest, changed):
                with self.subTest(module=name, exact=value == digest):
                    self.assertEqual(fresh.compile_policy(name, value),
                                     self.original['compile_policy'](name, value))

    def test_all_seven_exceptions_fall_back_for_other_bytes(self):
        exceptions = {fresh.EXCEPTION['module']: fresh.EXCEPTION['source_sha256'],
                      **fresh.LINUX_PENDING_SOURCE_PINS}
        self.assertEqual(len(exceptions), 7)
        for name, digest in exceptions.items():
            expected = 512 * 1024 ** 2 if name == fresh.EXCEPTION['module'] else fresh.GIB
            self.assertEqual(fresh.compile_policy(name, digest)['rss_cap_bytes'], expected)
            self.assertEqual(fresh.compile_policy(name, '0' * 64), fresh.runner_policy(45, 384 * 1024 ** 2))

    def test_malformed_hashes_rejected(self):
        for value in (None, 1, '', 'a' * 63, 'A' * 64, 'g' * 64):
            with self.subTest(value=value), self.assertRaises(RuntimeError):
                fresh.compile_policy('Example', value)

    def test_contract_is_existing_v3_policy_with_fresh_schema(self):
        actual, expected = fresh.resource_contract(), self.original['resource_contract']()
        self.assertEqual(actual.pop('schema'), 'rocq_fresh_linux_profile_v2')
        self.assertEqual(expected.pop('schema'), 'rocq_partial_extension_linux_profile_v3')
        self.assertEqual(actual, expected)
        self.assertEqual(actual['recursive_kernel_policy'], fresh.runner_policy(3600, 4 * fresh.GIB))

    def test_recorded_policy_mismatch_rejected(self):
        policy = fresh.runner_policy(300, 4 * fresh.GIB)
        fresh.verify_policy({'policy': policy}, policy)
        for key in policy:
            changed = dict(policy, **{key: None})
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                fresh.verify_policy({'policy': changed}, policy)

    def test_resume_and_changed_limits_rejected_before_io_or_jobs(self):
        base = ['rocq_fresh_v2.py', '--plan', '/not-read', '--prefix', '/not-read', '--build', '/not-created']
        options = [['--resume']] + [
            ['--' + name.replace('_', '-'), str(value + 1)] for name, value in fresh.PROFILE.items()]
        for extra in options:
            with self.subTest(options=extra), patch('sys.argv', base + extra), \
                    contextlib.redirect_stderr(io.StringIO()), \
                    patch.object(fresh, 'run', side_effect=AssertionError('must not run a job')), \
                    patch.object(Path, 'mkdir', side_effect=AssertionError('must not create a directory')):
                with self.assertRaises(SystemExit) as error:
                    fresh.main()
                self.assertEqual(error.exception.code, 2)

    def test_original_verifiers_are_byte_identical(self):
        before = (CLOUD / 'rocq_fresh.py').read_text()
        after = (CLOUD / 'rocq_fresh_v2.py').read_text()
        old = {n.name: ast.get_source_segment(before, n) for n in ast.parse(before).body if isinstance(n, ast.FunctionDef)}
        new = {n.name: ast.get_source_segment(after, n) for n in ast.parse(after).body if isinstance(n, ast.FunctionDef)}
        for name in old.keys() - {'main'}:
            with self.subTest(function=name):
                self.assertEqual(new[name], old[name])

if __name__ == '__main__':
    unittest.main()
