"""Pure completion-gate regressions: no live outputs, tools, processes or locks."""
import importlib.util
import copy
import json
from pathlib import Path
import sys
import tempfile
import types
import unittest
from unittest import mock

PATH = Path(__file__).with_name('review_native_conleche_v2.py')
spec = importlib.util.spec_from_file_location('native_review', PATH)
review = importlib.util.module_from_spec(spec)
spec.loader.exec_module(review)


class CompletedGateTests(unittest.TestCase):
    def good(self):
        return {'schema': 1, 'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None,
                'finished_utc': '2026-12-04T00:00:00+00:00', 'proof_acceptance': False,
                'full_port_complete': False, 'runner_sha256': review.RUNNER_SHA}

    def test_complete_gate_accepts_only_execution_success(self):
        review.completed_receipt_gate(self.good())

    def test_incomplete_or_resource_stopped_gate_rejects(self):
        for status in ('running', 'started', 'resource_stopped', 'not_started', 'failed'):
            with self.subTest(status=status):
                row = self.good()
                row['status'] = status
                with self.assertRaises(ValueError):
                    review.completed_receipt_gate(row)

    def test_missing_timestamp_failure_or_overclaim_rejects(self):
        for key, value in [('schema', True), ('schema', '1'), ('finished_utc', ''), ('exit_code', 1), ('exit_code', False), ('failure', 'reserve'),
                           ('proof_acceptance', True), ('full_port_complete', True), ('runner_sha256', 'changed')]:
            with self.subTest(key=key):
                row = self.good()
                row[key] = value
                with self.assertRaises(ValueError):
                    review.completed_receipt_gate(row)

    def test_incomplete_receipt_cannot_read_phase_or_load_worker(self):
        import json
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'receipt.json'
            row = self.good()
            row['status'] = 'running'
            path.write_text(json.dumps(row))
            with mock.patch.object(review, 'canonical_receipt_path', return_value=path), \
                    mock.patch.object(review, 'load_module', side_effect=AssertionError('worker must not load')):
                with self.assertRaisesRegex(ValueError, 'not completed'):
                    review.audit(path, review.sha(path))

    def test_wrong_receipt_anchor_rejects_before_json_reads(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'receipt.json'
            path.write_text('{}')
            with mock.patch.object(review, 'canonical_receipt_path', return_value=path), \
                    mock.patch.object(review, 'read', side_effect=AssertionError('receipt must not parse')):
                with self.assertRaisesRegex(ValueError, 'digest differs'):
                    review.audit(path, '0'*64)

    def test_warning_classifier_keeps_unreviewed_warnings_pending(self):
        self.assertEqual(review.classify_warning({'level': 'warning', 'message': 'unused variable'}),
                         'warning_requires_human_scope_review')
        self.assertEqual(review.classify_warning({'level': 'warning', 'message': "declaration uses 'sorry'"}),
                         'admitted_declaration_requires_failure')
        self.assertEqual(review.classify_warning({'level': 'error', 'message': 'elaboration failed'}),
                         'error_requires_failure')

    def test_phase_schema_child_exit_and_warning_boolean_are_strict(self):
        phase = {'schema': 1, 'status': 'default_build_passed_not_port_accepted', 'phase': 'conleche',
                 'worker_sha256': review.WORKER_SHA, 'full_port_complete': False, 'proof_acceptance': False,
                 'warning_review_required': False}
        review.completed_phase_gate(phase)
        for key,value in [('schema', True), ('schema', '1'), ('warning_review_required', 0), ('warning_review_required', 1)]:
            bad = {**phase, key:value}
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                review.completed_phase_gate(bad)
        review.child_exit_gate({'exit_code':0})
        for value in (False, 0.0, '0', 1):
            with self.subTest(exit_code=value), self.assertRaises(ValueError):
                review.child_exit_gate({'exit_code':value})

    def test_forged_classification_cannot_turn_errors_or_admissions_into_warnings(self):
        for entry, wanted in [
            ({'level': 'error', 'message': 'failed'}, 'error_requires_failure'),
            ({'level': 'warning', 'message': "declaration uses 'sorry'"}, 'admitted_declaration_requires_failure')]:
            entry['classification'] = 'warning_requires_human_scope_review'
            actual = review.classified_warnings([entry])
            self.assertEqual(actual[0]['classification'], wanted)

    def test_dynamic_helper_and_nested_imports_write_no_bytecode(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root/'nested_fixture.py').write_text('value = 7\n')
            helper = root/'helper_fixture.py'
            helper.write_text('import nested_fixture\nvalue = nested_fixture.value\n')
            before = {str(p.relative_to(root)): p.read_bytes() for p in root.rglob('*') if p.is_file()}
            previous = sys.dont_write_bytecode
            sys.dont_write_bytecode = False
            sys.path.insert(0, directory)
            try:
                result = review.load_module('helper_fixture', helper, review.sha(helper))
                self.assertEqual(result.value, 7)
                self.assertTrue(sys.dont_write_bytecode)
                self.assertEqual(before, {str(p.relative_to(root)): p.read_bytes() for p in root.rglob('*') if p.is_file()})
                self.assertFalse(any(p.name == '__pycache__' for p in root.rglob('*')))
            finally:
                sys.path.remove(directory)
                sys.modules.pop('nested_fixture', None)
                sys.dont_write_bytecode = previous


class CanonicalReceiptTests(unittest.TestCase):
    def test_actual_canonical_receipt_and_only_that_receipt_is_allowed(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            attempt = root/('20261204T010203-'+'a'*32)
            attempt.mkdir()
            canonical = attempt/'receipt.json'
            canonical.write_text('{}')
            alternate = attempt/'selected.json'
            alternate.write_text('{}')
            self.assertEqual(review.canonical_receipt_path(canonical, root), canonical)
            with self.assertRaisesRegex(ValueError, 'canonical receipt.json'):
                review.canonical_receipt_path(alternate, root)
            with self.assertRaisesRegex(ValueError, 'outside the planned'):
                review.canonical_receipt_path(canonical, root.parent)

    def test_receipt_symlink_alias_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            attempt = root/('20261204T010203-'+'a'*32)
            attempt.mkdir()
            actual = root/'real.json'
            actual.write_text('{}')
            (attempt/'receipt.json').symlink_to(actual)
            with self.assertRaisesRegex(ValueError, 'symlinked'):
                review.canonical_receipt_path(attempt/'receipt.json', root)

    def test_helper_verified_sibling_cannot_differ_from_selected_anchor(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'receipt.json'
            selected = {'policy': copy.deepcopy(review.POLICY), 'finished_utc': 'fixed'}
            path.write_text(json.dumps(selected))
            sibling = copy.deepcopy(selected)
            sibling['policy']['reserve_bytes'] = 2*1024**3
            helper = types.SimpleNamespace(
                command_record=lambda *args: {'receipt_sha256': review.sha(path)},
                verify_command=lambda *args: sibling)
            with self.assertRaisesRegex(ValueError, 'different receipt'):
                review.verify_anchored_command(helper, path, review.sha(path), selected)

    def test_anchored_raw_request_policy_must_match(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'receipt.json'
            selected = {'policy': copy.deepcopy(review.POLICY)}
            path.write_text(json.dumps(selected))
            raw = copy.deepcopy(selected)
            raw['policy']['reserve_bytes'] = 2*1024**3
            (path.parent/'request.json').write_text(json.dumps(raw))
            helper = types.SimpleNamespace(
                command_record=lambda *args: {'receipt_sha256': review.sha(path)},
                verify_command=lambda *args: selected)
            with self.assertRaisesRegex(ValueError, 'raw request'):
                review.verify_anchored_command(helper, path, review.sha(path), selected)


class MemoryEvidenceTests(unittest.TestCase):
    def memory(self):
        return {'host_total_bytes': 40, 'host_available_bytes': 30, 'effective_headroom_bytes': 22,
                'cgroups': [{'path': '/sys/fs/cgroup', 'usage_bytes': 10,
                             'limits_bytes': {'memory.max': 32, 'memory.high': None},
                             'events': {'oom': 0, 'oom_kill': 0, 'oom_group_kill': 0}}]}

    def test_headroom_recomputed_from_each_visible_limit(self):
        row = self.memory()
        self.assertEqual(review.check_memory(row), (22, ['/sys/fs/cgroup'], 40))
        row['cgroups'][0]['limits_bytes']['memory.high'] = 19
        row['effective_headroom_bytes'] = 9
        self.assertEqual(review.check_memory(row)[0], 9)
        row['cgroups'][0]['usage_bytes'] = 50
        row['effective_headroom_bytes'] = 0
        self.assertEqual(review.check_memory(row)[0], 0)

    def test_forged_headline_empty_hierarchy_or_changed_paths_rejected(self):
        row = self.memory()
        row['effective_headroom_bytes'] = 30
        with self.assertRaisesRegex(ValueError, 'reported headroom'):
            review.check_memory(row)
        row = self.memory()
        row['cgroups'] = []
        with self.assertRaisesRegex(ValueError, 'empty visible'):
            review.check_memory(row)
        with self.assertRaisesRegex(ValueError, 'visibility changed'):
            review.check_memory(self.memory(), ['/sys/fs/cgroup/other', '/sys/fs/cgroup'])

    def test_invalid_numeric_primitives_fail(self):
        for name, value in [('host_available_bytes', True), ('host_total_bytes', -1), ('effective_headroom_bytes', 22.0)]:
            row = self.memory()
            row[name] = value
            with self.subTest(name=name), self.assertRaises(ValueError):
                review.check_memory(row)
        for field, value in [('usage_bytes', -1), ('usage_bytes', True)]:
            row = self.memory()
            row['cgroups'][0][field] = value
            with self.assertRaises(ValueError):
                review.check_memory(row)
        for value in (False, -1, 32.0):
            row = self.memory()
            row['cgroups'][0]['limits_bytes']['memory.max'] = value
            with self.assertRaises(ValueError):
                review.check_memory(row)

    def test_full_policy_and_numeric_types_checked(self):
        review.check_policy(copy.deepcopy(review.POLICY))
        for name, value in [('live', 'unrestricted'), ('admission', 'none'), ('warning', ''), ('timeout_seconds', True)]:
            policy = copy.deepcopy(review.POLICY)
            policy[name] = value
            with self.subTest(name=name), self.assertRaises(ValueError):
                review.check_policy(policy)

    def test_sample_times_are_ordered_and_within_completed_elapsed(self):
        admission = self.memory()
        valid = [{'elapsed_seconds': t, 'memory': copy.deepcopy(admission)} for t in (0, 1, 2)]
        review.check_sample_history(valid, admission, 3)
        for times in [(0, 2, 1), (0, 1, 4), (0, float('nan')), (False,)]:
            samples = [{'elapsed_seconds': t, 'memory': copy.deepcopy(admission)} for t in times]
            with self.subTest(times=times), self.assertRaises(ValueError):
                review.check_sample_history(samples, admission, 3)
        with self.assertRaisesRegex(ValueError, 'empty resource'):
            review.check_sample_history([], admission, 3)

    def test_transient_oom_followed_by_final_counter_reset_rejects(self):
        admission = self.memory()
        final = copy.deepcopy(admission)
        sample = {'elapsed_seconds': 1, 'memory': copy.deepcopy(admission)}
        sample['memory']['cgroups'][0]['events']['oom'] = 1
        review.check_oom_frame(admission, final)
        with self.assertRaisesRegex(ValueError, 'visible OOM'):
            review.check_sample_history([sample], admission, 2)
        sample['memory'] = copy.deepcopy(admission)
        del sample['memory']['cgroups'][0]['events']['oom_group_kill']
        with self.assertRaisesRegex(ValueError, 'visibility changed'):
            review.check_sample_history([sample], admission, 2)


if __name__ == '__main__':
    unittest.main()
