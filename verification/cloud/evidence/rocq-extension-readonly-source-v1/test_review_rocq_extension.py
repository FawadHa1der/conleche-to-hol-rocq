#!/usr/bin/env python3
"""Synthetic read-only verifier regressions; never run a real proof/process."""
import builtins
import copy
from contextlib import contextmanager, ExitStack, redirect_stdout
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import review_rocq_extension as review
from test_rocq_extend import Fixture, GOOD_SUMMARY, put, sha

class SyntheticFixture(Fixture):
    def receipt(self, command, cwd, inputs, outputs, log):
        attempt, _ = super().receipt(command, cwd, inputs, outputs, log)
        tool = Path(command[0]).name
        seconds, cap = (30, review.GIB) if len(command) == 2 else \
            (120, review.GIB) if tool == 'coqdep' else (3600, 4 * review.GIB) if tool == 'coqchk' else (300, 4 * review.GIB)
        self.set_policy(attempt, review.policy(seconds, cap, 7 * review.GIB))
        return attempt, review.full.receipt_ref(attempt / 'receipt.json')

    def set_policy(self, attempt, policy):
        row = review.full.read(attempt / 'receipt.json')
        row['policy'] = policy
        request = review.full.read(attempt / 'request.json')
        request['policy'] = policy
        put(attempt / 'request.json', request)
        for filename in ('admission.json', 'final-memory.json'):
            put(attempt / filename, {'synthetic_fixture_only': True})
        (attempt / 'samples.jsonl').write_text('{"synthetic_fixture_only":true}\n')
        row['evidence_files'] = {name: sha(attempt / name) for name in row['evidence_files']}
        put(attempt / 'receipt.json', row)

@contextmanager
def readonly():
    before_env, before_cwd = dict(os.environ), os.getcwd()
    original_builtin, original_io = builtins.open, io.open
    def guard(original):
        def opened(file, mode='r', *args, **kwargs):
            if any(c in mode for c in 'wax+'):
                raise AssertionError('verifier filesystem write forbidden')
            return original(file, mode, *args, **kwargs)
        return opened
    with ExitStack() as stack:
        stack.enter_context(patch('builtins.open', side_effect=guard(original_builtin)))
        stack.enter_context(patch('io.open', side_effect=guard(original_io)))
        for target in ('os.open', 'os.mkdir', 'os.makedirs', 'os.remove', 'os.unlink', 'os.rename', 'os.replace',
                       'os.chmod', 'os.rmdir', 'os.chdir', 'subprocess.Popen', 'fcntl.flock',
                       'linux_job.run', 'rocq_extend.main', 'rocq_extend_partial_v3.main',
                       'rocq_partial.prepare', 'rocq_partial.execute', 'rocq_extend.copy_checked',
                       'rocq_extend.snapshot_origin'):
            stack.enter_context(patch(target, side_effect=AssertionError('verifier mutation/process/lock forbidden: ' + target)))
        yield
    assert dict(os.environ) == before_env and os.getcwd() == before_cwd

class Case:
    def __init__(self, base, partial=False, all_reused=False):
        self.base, self.is_partial = base, partial
        self.fixture = SyntheticFixture(base)
        self.prefix = self.fixture.prefix
        self.build = base / 'extension'
        self.plan = copy.deepcopy(self.fixture.plan)
        self.plan.update(proof_acceptance=False, full_port_complete=False)
        if partial:
            (self.fixture.origin / 'compiled/FixtureB.json').unlink()
            self.fixture.resultpath.unlink()
            self.parent = base / 'partial'
            review.partial.partial.prepare(self.fixture.origin, self.fixture.identitysha, self.prefix, self.parent, 1)
            def fake_kernel(command, cwd, evidence, inputs, outputs, *limits):
                attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, GOOD_SUMMARY)
                self.fixture.set_policy(attempt, review.policy(*limits))
                return attempt, review.full.read(attempt / 'receipt.json')
            with patch('linux_job.run', side_effect=fake_kernel), patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True):
                review.partial.partial.execute(self.parent, sha(self.parent / 'preflight.json'), self.prefix)
            self.parent_result = self.parent / 'partial-result.json'
        if all_reused:
            self.plan['order'], self.plan['targets'] = ['FixtureA'], ['FixtureA']
            self.plan['modules'] = {'FixtureA': self.plan['modules']['FixtureA']}
        else:
            source = base / 'FixtureC.v'
            source.write_text('(* synthetic new module; never compiled *)\n')
            self.plan['order'].append('FixtureC')
            self.plan['targets'] = ['FixtureC']
            self.plan['modules']['FixtureC'] = {'path': str(source), 'sha256': sha(source), 'imports': ['FixtureB']}
        self.plan_path, self.pins_path = base / 'plan.json', base / 'pins.json'
        put(self.plan_path, self.plan)
        put(self.pins_path, {n: row['sha256'] for n, row in self.plan['modules'].items()})
        driver_path = review.CLOUD / ('rocq_extend_partial_v3.py' if partial else 'rocq_extend.py')
        argv = ['python3', str(driver_path), '--plan', str(self.plan_path), '--source-pins', str(self.pins_path),
                '--prefix', str(self.prefix), '--build', str(self.build), '--source-root', str(base)]
        if partial:
            argv += ['--partial-result', str(self.parent_result), '--partial-result-sha256', sha(self.parent_result)]
        else:
            argv += ['--origin-kernel-result', str(self.fixture.resultpath), '--origin-kernel-result-sha256', self.fixture.resultsha,
                     '--origin-identity-sha256', self.fixture.identitysha,
                     '--compile-rss-gib', '2', '--audit-rss-gib', '2', '--audit-seconds', '1800']
        def fake_run(command, cwd, evidence, inputs, outputs, *limits):
            tool = Path(command[0]).name
            if tool == 'coqdep':
                log = ' '.join(n + '.v' for n in self.plan['order']) + '\n' if '-sort' in command else \
                    ''.join(n + '.vo: ' + n + '.v ' + ' '.join(d + '.vo' for d in self.plan['modules'][n]['imports']) + '\n' for n in self.plan['order'])
            elif tool == 'coqc':
                log = ''
                for path in outputs:
                    path.write_text('SYNTHETIC OBJECT; NOT A PROOF: ' + path.name)
            else:
                assert tool == 'coqchk'
                log = GOOD_SUMMARY
            attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, log)
            self.fixture.set_policy(attempt, review.policy(*limits))
            return attempt, review.full.read(attempt / 'receipt.json')
        with patch('linux_job.run', side_effect=fake_run), patch.object(sys, 'argv', argv[1:]), \
                patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True), redirect_stdout(io.StringIO()):
            (review.partial if partial else review.full).main()
        self.result_path = self.build / ('partial-extension-result.json' if partial else 'extension-result.json')
        self.identity_path, self.request_path = self.build / 'identity.json', self.build / 'request.json'
        identity = review.full.read(self.identity_path)
        self.launch_path = base / 'reviewed-launch.json'
        launch = {'command_argv': argv, 'driver_sha256': identity['driver_sha256'], 'plan_sha256': identity['plan_sha256'],
                  'source_pins_sha256': identity['source_pins_sha256'], 'proof_acceptance': False, 'full_port_complete': False}
        if partial:
            launch['partial_certificate_sha256'] = identity['partial_certificate_sha256']
        else:
            launch.update(origin_result_sha256=identity['origin_kernel_result_sha256'], origin_identity_sha256=identity['origin_identity_sha256'])
        put(self.launch_path, launch)
        self.anchors = [sha(self.result_path), sha(self.identity_path), sha(self.request_path)]
        self.launch_sha = sha(self.launch_path)

    def audit(self, launch=True):
        with readonly():
            return review.verify_completed_extension(self.result_path, *self.anchors, self.prefix,
                self.launch_path if launch else None, self.launch_sha if launch else None)

    def put(self, path, row):
        path.chmod(0o644)
        put(path, row)

    def mutate_json(self, path, change):
        row = review.full.read(path)
        change(row)
        self.put(path, row)

    def reanchor_result(self):
        self.anchors[0] = sha(self.result_path)

    def rewrite_command_receipt(self, label, change):
        result = review.full.read(self.result_path)
        ref = next(r for r in result['commands'] if r['label'] == label)
        path = Path(ref['receipt'])
        row = review.full.read(path)
        change(row)
        request = review.full.read(path.with_name('request.json'))
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
            request[key] = row[key]
        self.put(path.with_name('request.json'), request)
        row['evidence_files'] = {name: sha(path.with_name(name)) for name in row['evidence_files']}
        self.put(path, row)
        digest = sha(path)
        ref['receipt_sha256'] = digest
        if label.startswith('compile_'):
            self.mutate_json(self.build / 'compiled' / (label[8:] + '.json'), lambda m: m.update(receipt_sha256=digest))
        elif label == 'recursive_kernel':
            result['kernel_receipt']['receipt_sha256'] = digest
        else:
            self.mutate_json(self.build / ('coqdep.json' if label == 'coqdep_sort' else 'dependency-adjacency.json'),
                             lambda m: m.update(receipt_sha256=digest))
        self.put(self.result_path, result)
        self.reanchor_result()

class ReviewTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-readonly-extension-')
        self.addCleanup(self.tmp.cleanup)
        for target in ('linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
            blocker = patch(target, side_effect=AssertionError('real proof/process/lock forbidden'))
            blocker.start()
            self.addCleanup(blocker.stop)
        self.base = Path(self.tmp.name)

    def case(self, partial=False, all_reused=False):
        return Case(self.base, partial, all_reused)

    def test_full_complete_and_no_writes(self):
        c = self.case()
        before = {str(p): sha(p) for p in c.base.rglob('*') if p.is_file()}
        report = c.audit()
        self.assertEqual(report['status'], 'execution_evidence_verified')
        self.assertEqual((report['reused_modules'], report['compiled_modules']), (2, 1))
        self.assertFalse(report['proof_acceptance'])
        self.assertFalse(report['usable_as_origin'])
        self.assertEqual(before, {str(p): sha(p) for p in c.base.rglob('*') if p.is_file()})

    def test_partial_complete_and_optional_launch(self):
        c = self.case(partial=True)
        self.assertEqual(c.audit(launch=False)['compiled_modules'], 2)
        self.assertEqual(c.audit()['reused_modules'], 1)

    def test_all_reused_requires_and_verifies_final_kernel(self):
        c = self.case(all_reused=True)
        report = c.audit()
        self.assertEqual(report['compiled_modules'], 0)
        self.assertEqual([r['label'] for r in report['commands']], ['coqdep_sort', 'coqdep_adjacency', 'recursive_kernel'])

    def test_partial_all_reused_still_requires_kernel(self):
        c = self.case(partial=True, all_reused=True)
        report = c.audit()
        self.assertEqual(report['compiled_modules'], 0)
        self.assertEqual(report['commands'][-1]['label'], 'recursive_kernel')

    def test_missing_or_malformed_api_anchors(self):
        c = self.case()
        for index in range(3):
            for value in (None, '', 'a' * 63, 'A' * 64, '0' * 64):
                with self.subTest(index=index, value=value):
                    original = c.anchors[index]
                    c.anchors[index] = value
                    with self.assertRaises(RuntimeError): c.audit()
                    c.anchors[index] = original

    def test_strict_json_duplicates_and_nonfinite(self):
        for text in ('{"x":1,"x":2}', '{"x":NaN}', '{"x":Infinity}', '{"x":1e309}'):
            with self.assertRaises(RuntimeError): review.strict_json(text)

    def test_duplicate_keys_in_anchored_result_refused(self):
        c = self.case()
        text = c.result_path.read_text().rstrip()
        c.result_path.chmod(0o644)
        c.result_path.write_text(text[:-1] + ',"proof_acceptance":false}\n')
        c.reanchor_result()
        with self.assertRaisesRegex(RuntimeError, 'duplicate JSON key'): c.audit()

    def test_boolean_numeric_flag_is_refused(self):
        c = self.case()
        c.mutate_json(c.result_path, lambda r: r.update(proof_acceptance=0))
        c.reanchor_result()
        with self.assertRaisesRegex(RuntimeError, 'primitive false'): c.audit()

    def test_true_d68_marker_claim_refused(self):
        c = self.case()
        c.mutate_json(c.build / 'compiled/FixtureC.json', lambda r: r.update(full_port_complete=True))
        with self.assertRaisesRegex(RuntimeError, 'primitive false'): c.audit()

    def test_unknown_driver_or_failed_result(self):
        c = self.case()
        c.mutate_json(c.result_path, lambda r: r.update(status='not_passed'))
        c.reanchor_result()
        with self.assertRaisesRegex(RuntimeError, 'complete passed'): c.audit()

    def test_full_launch_plan_required(self):
        c = self.case()
        with self.assertRaisesRegex(RuntimeError, 'launch plan'): c.audit(launch=False)

    def test_launch_plan_wrong_anchor(self):
        c = self.case()
        c.launch_sha = '0' * 64
        with self.assertRaisesRegex(RuntimeError, 'anchored evidence'): c.audit()

    def test_anchored_launch_plan_limits_disagree(self):
        c = self.case()
        c.mutate_json(c.launch_path, lambda r: r['command_argv'].__setitem__(r['command_argv'].index('--compile-rss-gib') + 1, '3'))
        c.launch_sha = sha(c.launch_path)
        with self.assertRaisesRegex(RuntimeError, 'launch argv differs'): c.audit()

    def test_duplicate_scalar_launch_option_refused(self):
        c = self.case()
        c.mutate_json(c.launch_path, lambda r: r['command_argv'].extend(['--compile-rss-gib', '2']))
        c.launch_sha = sha(c.launch_path)
        with self.assertRaisesRegex(RuntimeError, 'duplicate scalar'): c.audit()

    def test_unknown_launch_option_refused(self):
        c = self.case()
        c.mutate_json(c.launch_path, lambda r: r['command_argv'].extend(['--resume', 'true']))
        c.launch_sha = sha(c.launch_path)
        with self.assertRaisesRegex(RuntimeError, 'unknown or duplicate'): c.audit()

    def test_mutable_outer_request_cannot_reauthorize_larger_cap(self):
        c = self.case()
        c.mutate_json(c.request_path, lambda r: r.update(compile_rss_gib=3))
        c.rewrite_command_receipt('compile_FixtureC', lambda r: r['policy'].update(rss_cap_bytes=3 * review.GIB))
        with self.assertRaisesRegex(RuntimeError, 'anchored evidence'): c.audit()

    def test_self_consistent_compile_policy_forgery_refused(self):
        c = self.case()
        c.rewrite_command_receipt('compile_FixtureC', lambda r: r['policy'].update(rss_cap_bytes=3 * review.GIB))
        with self.assertRaisesRegex(RuntimeError, 'expected resource policy'): c.audit()

    def test_self_consistent_kernel_policy_forgery_refused(self):
        c = self.case()
        c.rewrite_command_receipt('recursive_kernel', lambda r: r['policy'].update(timeout_seconds=1801))
        with self.assertRaisesRegex(RuntimeError, 'expected resource policy'): c.audit()

    def test_partial_rehashed_receipt_and_marker_policy_forgery_refused(self):
        c = self.case(partial=True)
        c.rewrite_command_receipt('compile_FixtureC', lambda r: r['policy'].update(rss_cap_bytes=review.GIB))
        c.mutate_json(c.build / 'compiled/FixtureC.json', lambda r: r['resource_policy'].update(rss_cap_bytes=review.GIB))
        with self.assertRaisesRegex(RuntimeError, 'expected resource policy'): c.audit()

    def test_self_consistent_missing_prerequisite_input_refused(self):
        c = self.case()
        c.rewrite_command_receipt('compile_FixtureC', lambda r: r['inputs'].pop(str(c.build / 'FixtureB.vo')))
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'): c.audit()

    def test_changed_current_source_refused(self):
        c = self.case()
        (c.base / 'FixtureC.v').write_text('changed source')
        with self.assertRaisesRegex(RuntimeError, 'anchored evidence'): c.audit()

    def test_changed_staged_source_refused(self):
        c = self.case()
        path = c.build / 'FixtureC.v'
        path.chmod(0o644)
        path.write_text('changed staged source')
        with self.assertRaisesRegex(RuntimeError, 'anchored evidence'): c.audit()

    def test_extra_object_refused(self):
        c = self.case()
        (c.build / 'Unexpected.vo').write_text('unverified object')
        with self.assertRaisesRegex(RuntimeError, 'file set differs'): c.audit()

    def test_extra_marker_refused(self):
        c = self.case()
        put(c.build / 'compiled/Unexpected.json', {})
        with self.assertRaisesRegex(RuntimeError, 'file set differs'): c.audit()

    def test_copy_lineage_change_refused(self):
        c = self.case()
        c.mutate_json(c.build / 'copies/FixtureA.json', lambda r: r.update(origin_identity_sha256='0' * 64))
        with self.assertRaises(RuntimeError): c.audit()

    def test_partial_certificate_change_refused(self):
        c = self.case(partial=True)
        c.mutate_json(c.parent_result, lambda r: r.update(compiled_subset_modules=0))
        with self.assertRaises(RuntimeError): c.audit()

    def test_partial_ultimate_compile_lineage_change_refused(self):
        c = self.case(partial=True)
        c.mutate_json(c.fixture.origin / 'compiled/FixtureA.json', lambda r: r.update(object_sha256='0' * 64))
        with self.assertRaises(RuntimeError): c.audit()

    def test_hidden_unlisted_receipt_refused(self):
        c = self.case()
        put(c.build / 'evidence/unlisted/receipt.json', {'status': 'command_failed'})
        with self.assertRaisesRegex(RuntimeError, 'file set differs'): c.audit()

    def test_unfinished_attempt_without_receipt_refused(self):
        c = self.case()
        put(c.build / 'evidence/unfinished/request.json', {'status': 'started'})
        with self.assertRaisesRegex(RuntimeError, 'file set differs'): c.audit()

    def test_unhashed_command_evidence_file_refused(self):
        c = self.case()
        r = review.full.read(c.result_path)
        (Path(r['kernel_receipt']['receipt']).parent / 'unlisted.txt').write_text('not hashed')
        with self.assertRaisesRegex(RuntimeError, 'file set differs'): c.audit()

    def test_snapshot_symlink_is_not_a_preserved_copy(self):
        c = self.case()
        index = review.full.read(c.build / 'origin-index.json')
        original, row = next(iter(index['metadata'].items()))
        copied = Path(row['snapshot'])
        copied.unlink()
        copied.symlink_to(original)
        with self.assertRaisesRegex(RuntimeError, 'snapshot tree'): c.audit()

    def test_reordered_terminal_commands_refused(self):
        c = self.case()
        c.mutate_json(c.result_path, lambda r: r['commands'].reverse())
        c.reanchor_result()
        with self.assertRaisesRegex(RuntimeError, 'command sequence'): c.audit()

    def test_kernel_proper_subset_refused(self):
        c = self.case()
        c.rewrite_command_receipt('recursive_kernel', lambda r: r['command'].__setitem__(-1, 'ConLeche.FixtureA'))
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'): c.audit()

    def test_all_four_unsafe_categories_and_missing_duplicate_summary(self):
        for category in review.full.fresh.CATEGORIES:
            with self.assertRaises(RuntimeError):
                review.full.fresh.kernel_summary(GOOD_SUMMARY.replace(category + ' <none>', category + ' Unsafe'))
        for log in ('', GOOD_SUMMARY + GOOD_SUMMARY):
            with self.assertRaises(RuntimeError): review.full.fresh.kernel_summary(log)

    def test_rehashed_unsafe_kernel_log_refused(self):
        c = self.case()
        result = review.full.read(c.result_path)
        log = Path(result['kernel_receipt']['receipt']).with_name('command.log')
        log.write_text(GOOD_SUMMARY.replace('Axioms: <none>', 'Axioms: Unsafe'))
        c.rewrite_command_receipt('recursive_kernel', lambda r: None)
        with self.assertRaisesRegex(RuntimeError, 'assumption category'): c.audit()

    def test_added_toolchain_file_refused(self):
        c = self.case()
        (c.prefix / 'lib/added').write_text('changed prefix inventory')
        with self.assertRaisesRegex(RuntimeError, 'inventory'): c.audit()

    def test_final_pass_detects_external_control_mutation(self):
        c = self.case()
        original, original_io = review.full.verify_origin, io.open
        count = 0
        def changing(*args):
            nonlocal count
            count += 1
            if count == 2:
                with original_io(c.request_path, 'w') as handle:
                    handle.write('{"changed_by_synthetic_external_actor":true}')
            return original(*args)
        with patch.object(review.full, 'verify_origin', side_effect=changing):
            with self.assertRaisesRegex(RuntimeError, 'evidence changed'): c.audit()

    def test_final_pass_detects_inventory_growth_after_second_origin_check(self):
        c = self.case()
        original, original_io = review.full.verify_origin, io.open
        count = 0
        def changing(*args):
            nonlocal count
            count += 1
            value = original(*args)
            if count == 2:
                with original_io(c.prefix / 'lib/external-added-file', 'w') as handle:
                    handle.write('synthetic external mutation')
            return value
        with patch.object(review.full, 'verify_origin', side_effect=changing):
            with self.assertRaisesRegex(RuntimeError, 'toolchain inventory changed'): c.audit()

if __name__ == '__main__':
    unittest.main(verbosity=2)
