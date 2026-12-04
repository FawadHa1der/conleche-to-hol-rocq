"""Pure source-block/temporary-fixture regressions; no real audit or tool reads."""
import ast
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
SOURCE = Path(__file__).resolve().parents[2] / 'review_native_conleche.py'
spec = importlib.util.spec_from_file_location('independent_native_audit', SOURCE)
review = importlib.util.module_from_spec(spec)
spec.loader.exec_module(review)

def source_block(start, end, arguments):
    """Compile original audit statements, unchanged, into a pure fixture hook."""
    tree = ast.parse(SOURCE.read_text())
    audit = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'audit')
    body = [node for node in audit.body if start <= node.lineno <= end]
    function = ast.FunctionDef(name='check', args=ast.arguments(posonlyargs=[],
        args=[ast.arg(arg=name) for name in arguments], kwonlyargs=[], kw_defaults=[], defaults=[]),
        body=body, decorator_list=[])
    module = ast.fix_missing_locations(ast.Module(body=[function], type_ignores=[]))
    scope = dict(vars(review))
    exec(compile(module, str(SOURCE), 'exec'), scope)
    return scope['check']

class IndependentNativeAuditTests(unittest.TestCase):
    def setUp(self):
        for target in ('subprocess.Popen', 'fcntl.flock'):
            guard = patch(target, side_effect=AssertionError('process/lock forbidden'))
            guard.start()
            self.addCleanup(guard.stop)

    def test_error_classification_cannot_be_overwritten(self):
        check = source_block(156, 157, ['current'])
        current = {'warnings_and_errors': [{'level': 'error', 'message': 'failure',
            'classification': 'warning_requires_human_scope_review'}]}
        with self.assertRaises(ValueError):
            check(current)

    def test_inconsistent_empty_cgroup_admission_is_rejected(self):
        check = source_block(159, 174, ['receipt_path', 'receipt'])
        gib = 1024 ** 3
        with tempfile.TemporaryDirectory(prefix='synthetic-native-admission-') as directory:
            root = Path(directory)
            memory = {'effective_headroom_bytes': 19 * gib, 'host_available_bytes': 0,
                'host_total_bytes': 32 * gib, 'cgroups': []}
            for name in ('admission.json', 'final-memory.json'):
                (root / name).write_text(json.dumps(memory))
            (root / 'samples.jsonl').write_text('')
            receipt = {'sampled_peak_group_rss_bytes': 0, 'minimum_headroom_bytes': 19 * gib,
                'elapsed_seconds': 1, 'leader': {'pid': 10}}
            with self.assertRaises(ValueError):
                check(root / 'receipt.json', receipt)

    def test_completion_requires_primitive_integer_exit(self):
        receipt = {'status': 'command_passed_not_proof_accepted', 'exit_code': False,
            'failure': None, 'finished_utc': '2026-12-04T00:00:00+00:00',
            'proof_acceptance': False, 'full_port_complete': False,
            'runner_sha256': review.RUNNER_SHA}
        with self.assertRaises(ValueError):
            review.completed_receipt_gate(receipt)

    def test_helper_import_writes_no_bytecode(self):
        with tempfile.TemporaryDirectory(prefix='synthetic-native-helper-') as directory:
            root = Path(directory)
            helper = root / 'harmless_helper.py'
            helper.write_text('VALUE = 1\n')
            old = sys.dont_write_bytecode
            try:
                sys.dont_write_bytecode = False
                review.load_module('harmless_fixture_helper', helper, review.sha(helper))
            finally:
                sys.dont_write_bytecode = old
            self.assertEqual(list(root.glob('__pycache__/*.pyc')), [])

if __name__ == '__main__':
    unittest.main(verbosity=2)
