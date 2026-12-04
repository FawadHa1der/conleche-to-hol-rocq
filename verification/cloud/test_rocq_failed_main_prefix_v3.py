#!/usr/bin/env python3
"""Isolated fake-only failed-prefix preparation/execution/auditor regressions."""
import sys
sys.dont_write_bytecode = True
from contextlib import ExitStack
import copy
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_failed_main_prefix_v3 as producer
import review_rocq_failed_main_prefix_v3 as reviewer
from failed_main_prefix_test_support_v3 import FailedMainFixture, fake_only, readonly, GOOD_SUMMARY, put, sha

C = producer.common

class Case:
    def __init__(self, base):
        self.fixture = FailedMainFixture(base)
        self.spec_path = base / 'origin-spec-reviewed.json'
        put(self.spec_path, self.fixture.spec)
        self.build = base / 'new-prefix'
        self.preparation = producer.prepare(self.spec_path, sha(self.spec_path), self.build)
        self.request_sha = sha(self.build / 'request.json')
        self.preflight_sha = sha(self.build / 'preflight.json')
        self.calls = []
        self.log_override = {}
        self.after_run = None
        self.after_role = None

    def fake_run(self, command, cwd, evidence, inputs, outputs, *limits):
        role = C.ROLES[len(self.calls)]
        self.calls.append((role, list(command), dict(os.environ), list(inputs), list(limits)))
        plan = C.ext.read(self.build / 'source-plan.json')
        if role == 'coqdep_sort':
            log = ' '.join(n + '.v' for n in plan['order']) + '\n'
        elif role == 'coqdep_adjacency':
            log = ''.join(n + '.vo: ' + n + '.v ' + ' '.join(d + '.vo' for d in plan['modules'][n]['imports']) + '\n' for n in plan['order'])
        else:
            log = GOOD_SUMMARY
        log = self.log_override.get(role, log)
        attempt, _ = self.fixture.fixture.receipt(command, cwd, inputs, outputs, log)
        self.fixture.fixture.set_policy(attempt, C.policy(*limits[:2]))
        if self.after_run is not None and role == self.after_role:
            self.after_run(attempt)
        return attempt, C.ext.read(attempt / 'receipt.json')

    def run(self):
        with patch('linux_job.run', side_effect=self.fake_run), patch.dict(os.environ, {'PATH': '/synthetic-ambient-ignored'}, clear=True):
            return producer.execute(self.build, self.request_sha, self.preflight_sha)

    def audit(self):
        path = self.build / 'failed-main-prefix-result.json'
        with (readonly(), patch.object(producer, 'execute', side_effect=AssertionError('auditor must never execute')),
                patch.object(producer, 'prepare', side_effect=AssertionError('auditor must never prepare'))):
            return reviewer.verify_completed(path, sha(path), self.request_sha, self.preflight_sha)

class PrefixTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='fake-failed-main-new-prefix-')
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.stack = ExitStack(); self.stack.enter_context(fake_only()); self.addCleanup(self.stack.close)

    def case(self):
        return Case(self.base)

    def test_complete_mixed_lineage_three_commands_and_readonly_audit(self):
        c = self.case()
        result = c.run()
        self.assertEqual(result['status'], 'new_closed_prefix_recursive_kernel_passed', result.get('exception'))
        self.assertEqual([r[0] for r in c.calls], list(C.ROLES))
        env = C.ext.read(c.build / 'runtime-environment.json')['environment']
        for _, _, actual, inputs, _ in c.calls:
            self.assertEqual(actual, env)
            self.assertIn(c.build / 'runtime-environment.json', inputs)
        self.assertEqual(c.calls[-1][-1], [3600, 16*C.GIB, 7*C.GIB])
        old = {str(p): sha(p) for p in self.base.rglob('*') if p.is_file()}
        report = c.audit()
        self.assertEqual(report['historical_kinds'], {'compiled': 1, 'reused_partial_certificate': 1})
        self.assertEqual(report['old_outer_exit_code'], 1)
        self.assertIsNone(report['new_outer_exit_code'])
        self.assertIs(report['usable_as_origin'], False)
        self.assertEqual(old, {str(p): sha(p) for p in self.base.rglob('*') if p.is_file()})

    def test_repaired_current_failed_source_does_not_change_historical_copy(self):
        fixture = FailedMainFixture(self.base)
        fixture.repair_working_source()
        spec = self.base / 'spec.json'; put(spec, fixture.spec)
        result = producer.prepare(spec, sha(spec), self.base / 'new-prefix')
        self.assertEqual(result['status'], 'prepared_no_kernel_execution')
        self.assertFalse((self.base / 'new-prefix/FixtureC.v').exists())

    def test_both_dependency_checks_mandatory_before_kernel(self):
        c = self.case(); c.log_override['coqdep_adjacency'] = 'FixtureA.vo: FixtureA.v\nFixtureB.vo: FixtureB.v\n'
        result = c.run()
        self.assertEqual(result['status'], 'not_passed')
        self.assertEqual(len(c.calls), 2)
        self.assertIn('adjacency differs', result['exception'])

    def test_bad_sort_prevents_adjacency_and_kernel(self):
        c = self.case(); c.log_override['coqdep_sort'] = 'FixtureA.v\n'
        self.assertEqual(c.run()['status'], 'not_passed')
        self.assertEqual(len(c.calls), 1)

    def test_environment_mutation_after_runner_refuses_pass(self):
        c = self.case(); c.after_role = 'coqdep_sort'
        c.after_run = lambda _: os.environ.__setitem__('COQPATH', '/unapproved')
        result = c.run()
        self.assertEqual(result['status'], 'not_passed')
        self.assertEqual(len(c.calls), 1)
        self.assertIn('effective environment', result['exception'])

    def test_unsupported_active_override_prevents_any_job(self):
        c = self.case()
        with patch.dict(os.environ, {'COQPATH': '/unapproved'}, clear=True), patch('linux_job.run', side_effect=AssertionError('must refuse before runner')):
            result = producer.execute(c.build, c.request_sha, c.preflight_sha)
        self.assertEqual(result['status'], 'not_passed')
        self.assertIn('unsupported active runtime override', result['exception'])

    def test_changed_preflight_and_missing_request_anchors_refused(self):
        c = self.case()
        for request, preflight in ((None, c.preflight_sha), (c.request_sha, '0'*64)):
            with self.assertRaises(RuntimeError):
                producer.execute(c.build, request, preflight)

    def test_resume_and_origin_overlap_refused(self):
        c = self.case()
        with self.assertRaises(RuntimeError):
            producer.prepare(c.spec_path, sha(c.spec_path), c.fixture.build / 'nested')
        self.assertEqual(c.run()['status'], 'new_closed_prefix_recursive_kernel_passed')
        with self.assertRaisesRegex(RuntimeError, 'one-shot'):
            producer.execute(c.build, c.request_sha, c.preflight_sha)

    def test_failed_or_forged_success_result_not_completed_certificate(self):
        c = self.case(); c.log_override['coqdep_sort'] = ''
        self.assertEqual(c.run()['status'], 'not_passed')
        with self.assertRaises(RuntimeError): c.audit()

    def test_added_kernel_raw_evidence_rejected_by_auditor(self):
        c = self.case(); self.assertEqual(c.run()['status'], 'new_closed_prefix_recursive_kernel_passed')
        result = C.ext.read(c.build / 'failed-main-prefix-result.json')
        Path(result['commands'][-1]['receipt']).with_name('extra.txt').write_text('unlisted')
        with self.assertRaises(RuntimeError): c.audit()

    def test_added_prefix_file_rejected_before_completion(self):
        c = self.case(); c.after_role = 'recursive_kernel'
        c.after_run = lambda _: (c.fixture.prefix / 'lib/unlisted.cmi').write_text('unlisted')
        self.assertEqual(c.run()['status'], 'not_passed')

    def test_new_copy_hardlink_rejected(self):
        c = self.case(); os.link(c.build / 'FixtureA.vo', self.base / 'external-hardlink')
        with self.assertRaisesRegex(RuntimeError, 'single-link'):
            producer.execute(c.build, c.request_sha, c.preflight_sha)

    def test_unsupported_interpreter_refused_without_execution(self):
        script = self.base / 'launcher'; script.write_text('#!/bin/sh\nexit 0\n'); script.chmod(0o755)
        with self.assertRaisesRegex(RuntimeError, 'native ELF'):
            C.executable_record(script, sha(script), C.Audit())

    def test_runtime_override_names_fail_closed(self):
        for name in ('COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','LD_PRELOAD','DYLD_INSERT_LIBRARIES','GLIBC_TUNABLES'):
            with self.subTest(name=name), patch.dict(os.environ,{name:'unapproved'},clear=True):
                with self.assertRaisesRegex(RuntimeError,'unsupported active'):
                    C.reject_overrides()

    def test_nonempty_kernel_assumptions_refuse_result(self):
        c=self.case(); c.log_override['recursive_kernel']=GOOD_SUMMARY.replace('Axioms:', 'Axioms: unsafe_constant')
        result=c.run(); self.assertEqual(result['status'],'not_passed')

    def test_late_new_kernel_raw_mutation_after_last_code_guard_refused(self):
        c=self.case(); state={'complete':False,'injected':False}
        original_verify=C.verify_commands; original_guard=producer.code_guard
        def verified(*args,**kwargs):
            value=original_verify(*args,**kwargs);state['complete']=True;return value
        def guarded():
            original_guard()
            if state['complete'] and not state['injected']:
                state['injected']=True
                receipt=next((c.build/'evidence').glob('*/receipt.json'))
                # Target the kernel attempt by inspecting literal command role.
                receipt=next(p for p in (c.build/'evidence').glob('*/receipt.json') if Path(C.ext.read(p)['command'][0]).name=='coqchk')
                p=receipt.with_name('command.log');p.chmod(0o644);p.write_text(p.read_text()+'late mutation\n')
        with patch.object(C,'verify_commands',side_effect=verified),patch.object(producer,'code_guard',side_effect=guarded):
            result=c.run()
        self.assertTrue(state['injected']);self.assertEqual(result['status'],'not_passed')

    def test_late_extra_kernel_raw_file_refused(self):
        c=self.case();state={'complete':False,'injected':False}
        original_verify=C.verify_commands;original_guard=producer.code_guard
        def verified(*args,**kwargs):
            value=original_verify(*args,**kwargs);state['complete']=True;return value
        def guarded():
            original_guard()
            if state['complete'] and not state['injected']:
                state['injected']=True
                p=next(p for p in (c.build/'evidence').glob('*/receipt.json') if Path(C.ext.read(p)['command'][0]).name=='coqchk')
                p.with_name('unlisted.cmi').write_text('late file')
        with patch.object(C,'verify_commands',side_effect=verified),patch.object(producer,'code_guard',side_effect=guarded):
            result=c.run()
        self.assertTrue(state['injected']);self.assertEqual(result['status'],'not_passed')

    def test_rehashed_wrong_new_kernel_policy_refused(self):
        c=self.case();self.assertEqual(c.run()['status'],'new_closed_prefix_recursive_kernel_passed')
        resultpath=c.build/'failed-main-prefix-result.json';result=C.ext.read(resultpath)
        command=result['commands'][-1];path=Path(command['receipt']);row=C.ext.read(path)
        req=C.ext.read(path.with_name('request.json'));row['policy']['rss_cap_bytes']=32*C.GIB;req['policy']=row['policy']
        c.fixture.put(path.with_name('request.json'),req)
        row['evidence_files']['request.json']=sha(path.with_name('request.json'));c.fixture.put(path,row)
        command['receipt_sha256']=sha(path)
        postpath=c.build/'environment-results/recursive_kernel.json';post=C.ext.read(postpath);post['receipt_sha256']=sha(path)
        c.fixture.put(postpath,post);c.fixture.put(resultpath,result)
        with self.assertRaisesRegex(RuntimeError,'expected resource policy'):c.audit()

    def test_auditor_final_callback_extra_attempt_refused(self):
        c=self.case();self.assertEqual(c.run()['status'],'new_closed_prefix_recursive_kernel_passed')
        original=reviewer.code_guard;state={'calls':0}
        def guarded():
            original();state['calls']+=1
            if state['calls']==2:(c.build/'evidence/unlisted-attempt').mkdir()
        path=c.build/'failed-main-prefix-result.json'
        # Deliberately permit only this fake mutation; positive audit test above
        # separately enforces read-only audit behavior with all writes blocked.
        with patch.object(reviewer,'code_guard',side_effect=guarded):
            with self.assertRaises(RuntimeError):reviewer.verify_completed(path,sha(path),c.request_sha,c.preflight_sha)
        self.assertEqual(state['calls'],2)

    def test_preparation_final_callback_cannot_return_unverified_new_anchor(self):
        fixture=FailedMainFixture(self.base);spec=self.base/'spec.json';put(spec,fixture.spec)
        build=self.base/'fresh';original=producer.code_guard;state={'calls':0}
        def guarded():
            original();state['calls']+=1
            if state['calls']==2:
                path=build/'preflight.json';row=C.ext.read(path);row['usable_as_origin']=True
                path.chmod(0o644);put(path,row)
        with patch.object(producer,'code_guard',side_effect=guarded):
            with self.assertRaises(RuntimeError):producer.prepare(spec,sha(spec),build)
        self.assertEqual(state['calls'],2)
        self.assertTrue((build/'preparation-failure.json').is_file())

    def test_unlisted_empty_snapshot_directory_refused(self):
        c=self.case();(c.build/'origin-evidence/unlisted-empty').mkdir()
        with self.assertRaisesRegex(RuntimeError,'snapshot directory'):
            producer.execute(c.build,c.request_sha,c.preflight_sha)

if __name__ == '__main__':
    unittest.main()
