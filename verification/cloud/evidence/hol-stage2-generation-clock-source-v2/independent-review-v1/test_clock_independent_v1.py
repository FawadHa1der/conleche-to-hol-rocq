"""Independent memory-only review of clock V2 delta. No production entry runs."""
import ast
import copy
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
from types import SimpleNamespace
import unittest

HERE = Path(__file__).absolute().parent
PACKET = HERE.parent
CLOUD = PACKET.parent.parent
RAW = (PACKET / 'generation_clock_v2.py').read_bytes()
OLD = (PACKET.parent / 'hol-stage2-generation-clock-source-v1/generation_clock_v1.py').read_bytes()
TREE = ast.parse(RAW)
SELECT = {'require', 'sha', 'digest', 'canonical', 'strict_json', 'fields', 'path_text',
          'canonical_runner_inputs', '_pin_inputs', '_write_input_observation', '_load_observer'}
N = {'__name__': 'independent_clock_delta'}
body = [n for n in TREE.body if isinstance(n, (ast.Import, ast.ImportFrom, ast.Assign)) or
        isinstance(n, ast.FunctionDef) and n.name in SELECT]
exec(compile(ast.Module(body=body, type_ignores=[]), '<selected-clock-source>', 'exec'), N)

# Reuse only the sealed in-memory filesystem model. Its test cases and source
# module loader do not execute. These new tests drive the actual cleared CLI's
# _Capture AST through that fake syscall surface.
fixture_path = CLOUD / 'evidence/hol-stage2-artifact-observer-source-v2/test_artifact_observer_v2.py'
fixture_tree = ast.parse(fixture_path.read_bytes())
FLAGS = SimpleNamespace(O_RDONLY=0, O_NONBLOCK=2048, O_NOFOLLOW=131072,
                        O_CLOEXEC=524288, O_DIRECTORY=65536)
F = {'PurePosixPath': PurePosixPath, 'SimpleNamespace': SimpleNamespace, 'stat': stat, 'FLAGS': FLAGS}
fake = next(n for n in fixture_tree.body if isinstance(n, ast.ClassDef) and n.name == 'FakeFS')
exec(compile(ast.Module(body=[fake], type_ignores=[]), '<sealed-memory-fs-model>', 'exec'), F)
FakeFS = F['FakeFS']
OBSERVER_RAW = (CLOUD / 'hol_stage2_artifact_observer_cli_v1.py').read_bytes()
O = {'hashlib': hashlib, 'json': json, 'math': math, 'PurePosixPath': PurePosixPath,
     're': re, 'stat': stat, 'os': FLAGS}
observer_tree = ast.parse(OBSERVER_RAW)
observer_body = [n for n in observer_tree.body if isinstance(n, (ast.Assign, ast.FunctionDef)) or
                 isinstance(n, ast.ClassDef) and n.name == '_Capture']
exec(compile(ast.Module(body=observer_body, type_ignores=[]), '<cleared-observer-memory-only>', 'exec'), O)


def fixture():
    fs = FakeFS()
    fs.symlink('/sample/middle', 'a')
    fs.nodes['/sample/link']['target'] = 'middle'
    files = {'/sample/a': hashlib.sha256(b'abc').hexdigest(),
             '/sample/link': hashlib.sha256(b'abc').hexdigest(),
             '/sample/sub/b': hashlib.sha256(b'data').hexdigest()}
    observer = SimpleNamespace(_Capture=O['_Capture'], _OS=lambda: fs)
    return fs, files, observer


class MemoryCaptureChecks(unittest.TestCase):
    def test_actual_cleared_core_retains_complete_alias_chain(self):
        fs, files, observer = fixture(); original = dict(files)
        before = N['_pin_inputs'](files, observer)
        after = N['_pin_inputs'](files, observer)
        self.assertEqual(before, after)
        self.assertEqual(before['files'], files)
        self.assertEqual(files, original)
        self.assertIn('/sample/middle', before['paths'])
        self.assertEqual(before['paths']['/sample/link']['link_target'], 'middle')
        self.assertEqual(before['paths']['/sample/middle']['link_target'], 'a')
        self.assertEqual(N['canonical_runner_inputs'](files, before['paths']),
                         {'/sample/a': files['/sample/a'], '/sample/sub/b': files['/sample/sub/b']})
        self.assertFalse(fs.fds)
        self.assertFalse(any(row[0] == 'listdir' for row in fs.audit))

    def test_missing_explicit_target_refuses(self):
        fs, files, observer = fixture(); del files['/sample/a']
        with self.assertRaisesRegex(ValueError, 'target absent'):
            N['_pin_inputs'](files, observer)
        self.assertFalse(fs.fds)

    def test_wrong_logical_hash_refuses(self):
        fs, files, observer = fixture(); files['/sample/link'] = 'a' * 64
        with self.assertRaisesRegex(ValueError, 'bytes changed'):
            N['_pin_inputs'](files, observer)
        self.assertFalse(fs.fds)

    def test_read_fault_closes_all_cleared_core_descriptors(self):
        fs, files, observer = fixture()
        def fail(fs, operation, *args):
            if operation == 'read': raise OSError('fictional read failure')
        fs.hook = fail
        with self.assertRaises(OSError): N['_pin_inputs'](files, observer)
        self.assertFalse(fs.fds)

    def test_retargeted_intermediate_link_refuses(self):
        fs, files, observer = fixture(); fired = []
        def change(fs, operation, *args):
            if operation == 'read' and not fired:
                fired.append(True)
                fs.nodes['/sample/middle']['target'] = 'sub/b'
                fs.nodes['/sample/middle']['time'] += 1
        fs.hook = change
        with self.assertRaises(ValueError): N['_pin_inputs'](files, observer)
        self.assertTrue(fired); self.assertFalse(fs.fds)

    def test_same_bytes_new_inode_changes_complete_observation(self):
        fs, files, observer = fixture()
        before = N['_pin_inputs'](files, observer)
        fs.file('/sample/a', b'abc')
        after = N['_pin_inputs'](files, observer)
        self.assertEqual(before['files'], after['files'])
        self.assertNotEqual(before['paths'], after['paths'])
        self.assertFalse(fs.fds)

    def test_directory_alias_inventory_root_remains_refused(self):
        fs, files, observer = fixture(); fs.symlink('/alias', '/sample')
        # Per-input identity capture can traverse an ancestor alias while the
        # unchanged full job39 observer still rejects it as a complete root.
        files['/alias/a'] = files['/sample/a']
        N['_pin_inputs'](files, observer)
        catalog = O['canonical_json']({'schema': 'hol_stage2_artifact_observation_catalog_v1',
            'scope': O['SCOPE'], 'files': ['/alias/a'], 'roots': ['/alias']})
        with self.assertRaisesRegex(ValueError, 'directory alias'):
            O['_observe_with_ops'](catalog, fs)
        self.assertFalse(fs.fds)

    def test_special_file_refuses_before_stream_read(self):
        fs, files, observer = fixture(); fs.nodes['/sample/a']['kind'] = stat.S_IFIFO
        with self.assertRaises(ValueError): N['_pin_inputs'](files, observer)
        self.assertFalse(any(row[0] == 'read' for row in fs.audit)); self.assertFalse(fs.fds)


class BoundAndDependencyChecks(unittest.TestCase):
    def test_observation_cap_checked_before_exclusive_write(self):
        writes = []
        old_limit = N['MAX_INPUT_OBSERVATION_BYTES']
        self.assertEqual(old_limit, 32 * 2**20)
        N['_exclusive'] = lambda path, raw: writes.append((path, raw))
        N['MAX_INPUT_OBSERVATION_BYTES'] = 20
        try:
            with self.assertRaisesRegex(ValueError, 'source bound'):
                N['_write_input_observation']('/fictional/output', {'data': 'x' * 30})
            self.assertFalse(writes)
        finally:
            N['MAX_INPUT_OBSERVATION_BYTES'] = old_limit
            del N['_exclusive']

    def test_complete_written_observation_digest(self):
        writes = []
        N['_exclusive'] = lambda path, raw: writes.append((path, raw))
        try:
            result = N['_write_input_observation']('/fictional/output', {'files': {}, 'paths': {}})
            self.assertEqual(len(writes), 1)
            self.assertEqual(result, hashlib.sha256(writes[0][1]).hexdigest())
            self.assertEqual(json.loads(writes[0][1]), {'files': {}, 'paths': {}})
        finally: del N['_exclusive']

    def test_changed_dependency_source_refuses_before_eval(self):
        N['_raw_file'] = lambda path: b'raise RuntimeError("must never evaluate")\n'
        try:
            with self.assertRaisesRegex(ValueError, 'observer source changed'):
                N['_load_observer']('/fictional/source')
        finally: del N['_raw_file']

    def test_exact_cleared_observer_source_hash(self):
        self.assertEqual(hashlib.sha256(OBSERVER_RAW).hexdigest(), N['OBSERVER_SHA'])

    def test_loaded_module_name_cannot_invoke_cleared_cli_entry(self):
        function = next(n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name == '_load_observer')
        literals = [n.value for n in ast.walk(function) if isinstance(n, ast.Constant) and isinstance(n.value, str)]
        self.assertIn('_g04_cleared_artifact_observer', literals)
        last = observer_tree.body[-1]
        self.assertIsInstance(last, ast.If)
        self.assertEqual(ast.unparse(last.test), "__name__ == '__main__'")


class SourceConservationChecks(unittest.TestCase):
    def test_exact_clock_source_and_old_source_hashes(self):
        self.assertEqual(hashlib.sha256(RAW).hexdigest(), '3aeaa45fc053338b0e358e17eee5659456fd0c08594c8c69fb2deabff84db37f')
        self.assertEqual(hashlib.sha256(OLD).hexdigest(), '3039762193e6f1a2f6835d84dbd9f1da9d9ec27b9e4b6b2cab891e2c857a35ef')

    def test_ledger_policy_and_all_unchanged_functions_conserved(self):
        old = {n.name: ast.dump(n) for n in ast.parse(OLD).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        new = {n.name: ast.dump(n) for n in TREE.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        changes = {'_open_parent', '_validate_terminal', 'produce'}
        for name in set(old) - changes: self.assertEqual(old[name], new[name], name)
        self.assertEqual(set(new) - set(old), {'canonical_runner_inputs', '_load_observer', '_pin_inputs', '_write_input_observation'})

    def test_projection_equals_binder_with_stricter_artifact_path_check(self):
        binder = ast.parse((PACKET.parent / 'hol-stage2-std-exit-binding-source-v2/hol_stage2_linux_binding_v2.py').read_bytes())
        expected = next(n for n in binder.body if isinstance(n, ast.FunctionDef) and n.name == 'canonical_runner_inputs')
        actual = copy.deepcopy(next(n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name == 'canonical_runner_inputs'))
        for node in ast.walk(actual):
            if isinstance(node, ast.Name) and node.id == 'path_text': node.id = 'absolute'
        self.assertEqual(ast.dump(actual), ast.dump(expected))

    def test_producer_checks_complete_before_after_identity_maps(self):
        produce = next(n for n in TREE.body if isinstance(n, ast.FunctionDef) and n.name == 'produce')
        equalities = [ast.unparse(n) for n in ast.walk(produce) if isinstance(n, ast.Compare)]
        self.assertIn('after_inputs == before_inputs', equalities)
        calls = [n for n in ast.walk(produce) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                 and isinstance(n.func.value, ast.Name) and n.func.value.id == 'runner' and n.func.attr == 'run']
        self.assertEqual(len(calls), 1)
        self.assertEqual([ast.unparse(a) for a in calls[0].args[-3:]], ["job['seconds']", 'GIB', '7 * GIB'])
        self.assertEqual({k.arg: ast.unparse(k.value) for k in calls[0].keywords}, {'lock': 'Path(LOCK)', 'interval': '0.1'})


if __name__ == '__main__': unittest.main(verbosity=2)
