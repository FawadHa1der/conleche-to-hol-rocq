"""Pure helper and exact resource-block tests; no actual audit/build/tool reads."""
import ast
import copy
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
SOURCE = Path(__file__).resolve().parents[2] / 'review_native_conleche_v2.py'
spec = importlib.util.spec_from_file_location('independent_native_audit_v2', SOURCE)
review = importlib.util.module_from_spec(spec)
spec.loader.exec_module(review)
GIB = 1024 ** 3

def resource_block():
    tree = ast.parse(SOURCE.read_text())
    audit = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'audit')
    begin = next(index for index, node in enumerate(audit.body) if isinstance(node, ast.Assign)
        and any(isinstance(target, ast.Name) and target.id == 'attempt' for target in node.targets))
    end = next(index for index, node in enumerate(audit.body) if any(isinstance(child, ast.Constant)
        and child.value == 'final evidence changed during review' for child in ast.walk(node)))
    function = ast.FunctionDef(name='check', args=ast.arguments(posonlyargs=[],
        args=[ast.arg(arg='receipt_path'), ast.arg(arg='receipt')], kwonlyargs=[], kw_defaults=[], defaults=[]),
        body=audit.body[begin:end], decorator_list=[])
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

    def test_forged_classification_stays_fatal(self):
        row = {'level': 'error', 'message': 'failed', 'classification': 'warning_requires_human_scope_review'}
        self.assertEqual(review.classified_warnings([row])[0]['classification'], 'error_requires_failure')

    def test_boolean_completion_is_rejected(self):
        receipt = {'schema': 1, 'status': 'command_passed_not_proof_accepted', 'exit_code': False,
            'failure': None, 'finished_utc': '2026-12-04T00:00:00+00:00',
            'proof_acceptance': False, 'full_port_complete': False, 'runner_sha256': review.RUNNER_SHA}
        with self.assertRaises(ValueError):
            review.completed_receipt_gate(receipt)

    def test_phase_schema_and_warning_primitives_are_exact(self):
        phase = {'schema': 1, 'status': 'default_build_passed_not_port_accepted',
            'phase': 'conleche', 'worker_sha256': review.WORKER_SHA,
            'proof_acceptance': False, 'full_port_complete': False, 'warning_review_required': False}
        review.completed_phase_gate(phase)
        for key, value in (('schema', True), ('schema', 2), ('warning_review_required', 0)):
            changed = dict(phase)
            changed[key] = value
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                review.completed_phase_gate(changed)

    def test_child_exit_requires_primitive_integer_zero(self):
        review.child_exit_gate({'exit_code': 0})
        for value in (False, 0.0, 1):
            with self.subTest(value=value), self.assertRaises(ValueError):
                review.child_exit_gate({'exit_code': value})

    def test_dynamic_import_is_readonly(self):
        with tempfile.TemporaryDirectory(prefix='synthetic-native-helper-') as directory:
            root = Path(directory)
            helper = root / 'helper.py'
            helper.write_text('VALUE = 1\n')
            old = sys.dont_write_bytecode
            try:
                sys.dont_write_bytecode = False
                review.load_module('harmless_independent_fixture', helper, review.sha(helper))
            finally:
                sys.dont_write_bytecode = old
            self.assertEqual(list(root.glob('__pycache__/*.pyc')), [])

    def test_alternate_receipt_name_is_rejected(self):
        with tempfile.TemporaryDirectory(prefix='synthetic-native-receipt-') as directory:
            root = Path(directory)
            attempt = root / ('20261204T010203-' + 'a' * 32)
            attempt.mkdir()
            canonical = attempt / 'receipt.json'
            canonical.write_text('{}')
            other = attempt / 'alternate.json'
            other.write_text('{}')
            self.assertEqual(review.canonical_receipt_path(canonical, root), canonical)
            with self.assertRaises(ValueError):
                review.canonical_receipt_path(other, root)

    def test_helper_return_cannot_split_selected_receipt(self):
        with tempfile.TemporaryDirectory(prefix='synthetic-native-anchor-') as directory:
            path = Path(directory) / 'receipt.json'
            selected = {'policy': copy.deepcopy(review.POLICY)}
            path.write_text(json.dumps(selected))
            changed = copy.deepcopy(selected)
            changed['policy']['rss_cap_bytes'] = 24 * GIB
            helper = types.SimpleNamespace(command_record=lambda *args: {'receipt_sha256': review.sha(path)},
                verify_command=lambda *args: changed)
            with self.assertRaises(ValueError):
                review.verify_anchored_command(helper, path, review.sha(path), selected)

    def test_full_policy_labels_are_bound(self):
        row = copy.deepcopy(review.POLICY)
        row['admission'] = 'no admission constraint'
        with self.assertRaises(ValueError):
            review.check_policy(row)

    def memory(self):
        return {'utc': '2026-12-04T00:00:00+00:00', 'host_total_bytes': 40 * GIB,
            'host_available_bytes': 24 * GIB, 'effective_headroom_bytes': 24 * GIB,
            'scope': 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable',
            'cgroups': [{'path': '/sys/fs/cgroup', 'usage_bytes': 8 * GIB,
                'limits_bytes': {'memory.max': 32 * GIB, 'memory.high': None},
                'events': {'oom': 0, 'oom_kill': 0, 'oom_group_kill': 0}}]}

    def check_resources(self, mutate=None):
        admission, final = self.memory(), self.memory()
        samples = [{'memory': self.memory(), 'elapsed_seconds': elapsed,
            'members': [{'pid': 10, 'ppid': 9, 'pgrp': 10, 'start_ticks': 1,
                'rss_bytes': GIB, 'state': 'R'}]} for elapsed in (0.5, 1)]
        receipt = {'sampled_peak_group_rss_bytes': GIB, 'minimum_headroom_bytes': 24 * GIB,
            'elapsed_seconds': 2, 'leader': {'pid': 10, 'ppid': 9, 'pgrp': 10, 'start_ticks': 1}}
        if mutate:
            mutate(admission, final, samples, receipt)
        with tempfile.TemporaryDirectory(prefix='synthetic-native-resources-') as directory:
            root = Path(directory)
            (root / 'admission.json').write_text(json.dumps(admission))
            (root / 'final-memory.json').write_text(json.dumps(final))
            (root / 'samples.jsonl').write_text(''.join(json.dumps(sample) + '\n' for sample in samples))
            resource_block()(root / 'receipt.json', receipt)

    def test_consistent_resource_evidence_is_accepted(self):
        self.check_resources()

    def test_forged_admission_headline_is_rejected(self):
        with self.assertRaises(ValueError):
            self.check_resources(lambda admission, *_: admission.update(host_available_bytes=0))

    def test_empty_visible_hierarchy_is_rejected(self):
        with self.assertRaises(ValueError):
            self.check_resources(lambda admission, *_: admission.update(cgroups=[]))

    def test_intermediate_oom_cannot_disappear(self):
        with self.assertRaises(ValueError):
            self.check_resources(lambda a, f, samples, r: samples[0]['memory']['cgroups'][0]['events'].update(oom=1))

    def test_sample_time_cannot_exceed_final_elapsed(self):
        with self.assertRaises(ValueError):
            self.check_resources(lambda a, f, samples, r: samples[-1].update(elapsed_seconds=3))

    def test_sample_times_cannot_reverse(self):
        with self.assertRaises(ValueError):
            self.check_resources(lambda a, f, samples, r: samples[-1].update(elapsed_seconds=0.25))

if __name__ == '__main__':
    unittest.main(verbosity=2)
