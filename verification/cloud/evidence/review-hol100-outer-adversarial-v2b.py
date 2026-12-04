#!/usr/bin/env python3
"""Independent guarded source/fixture review; never call actual preflight."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
import os
import unittest
from unittest.mock import patch

CLOUD = Path(__file__).resolve().parent.parent
OUT = CLOUD / 'evidence/hol-remaining100-outer-independent-rerun-v2'
OUT.mkdir(exist_ok=False)
test_path = CLOUD / 'evidence/hol-remaining100-launch-source-v2/test-launcher.py'
spec = importlib.util.spec_from_file_location('hol100_author_outer_fixtures', test_path)
t = importlib.util.module_from_spec(spec); sys.modules[spec.name] = t; spec.loader.exec_module(t)
m = t.m

class Independent(t.Fixtures):
    def test_request_only_policy_integer_float_alias_rejected(self):
        a, q, r = self.receipt()
        q = copy.deepcopy(q)  # Author fixture shares nested policy with receipt.
        q['policy']['timeout_seconds'] = 1.0
        t.js(a/'request.json',q); r['evidence_files']['request.json']=t.sha(a/'request.json'); t.js(a/'receipt.json',r)
        with self.assertRaisesRegex(ValueError, 'request/receipt mismatch'):
            m.terminal_receipt(m.Snapshot(),a/'receipt.json',q['command'],self.root)

    def test_paired_native_policy_integer_float_alias_rejected(self):
        plan, result = t.PredecessorChainTests.chain(self)
        path=Path(plan['predecessors']['native']['receipt_path'])
        r=json.loads(path.read_text()); q=json.loads(path.with_name('request.json').read_text())
        for row in (r,q): row['policy']['timeout_seconds']=43200
        t.js(path.with_name('request.json'),q); r['evidence_files']['request.json']=t.sha(path.with_name('request.json'));t.js(path,r)
        with patch.object(m,'ROOT',self.root), self.assertRaisesRegex(ValueError,'native resource identity'):
            m.predecessors(m.Snapshot(),plan)

    def test_false_outer_exit_even_equal_stdout_rejected(self):
        gate,out,col=self.gate();out['outer_exit_code']=False;col['tool_result']['output']=json.dumps(out)
        t.js(Path(gate['outcome_path']),out);t.js(Path(gate['collection_path']),col)
        with self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)

    def test_negative_and_boolean_wall_rejected(self):
        gate,out,col=self.gate()
        for value in (-1,False):
            col['tool_result']['wall_time_seconds']=value;t.js(Path(gate['collection_path']),col)
            with self.subTest(value=value),self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)

    def test_non_utc_and_reversed_outer_chronology_rejected(self):
        gate,out,col=self.gate()
        for value in ('2026-01-01T00:00:00','2026-01-02T00:00:00+00:00'):
            out['started_utc']=value;col['tool_result']['output']=json.dumps(out)
            t.js(Path(gate['outcome_path']),out);t.js(Path(gate['collection_path']),col)
            with self.subTest(value=value),self.assertRaises(ValueError):m.collected(m.Snapshot(),gate)

    def test_native_694_overlap_rejected(self):
        plan,result=t.PredecessorChainTests.chain(self);g=plan['predecessors']['promotion694']
        p=Path(g['outcome_path']);out=json.loads(p.read_text());out['started_utc']='2026-01-01T00:00:00+00:00';t.js(p,out)
        p=Path(g['collection_path']);col=json.loads(p.read_text());col['tool_result']['output']=json.dumps(out);t.js(p,col)
        with patch.object(m,'ROOT',self.root),self.assertRaisesRegex(ValueError,'predates native completion'):
            m.predecessors(m.Snapshot(),plan)

    def test_694_kernel_receipt_outside_generation_rejected(self):
        plan,result=t.PredecessorChainTests.chain(self);r=result['commands'][-1];r['receipt']=str(self.root/'elsewhere/receipt.json')
        result['kernel_receipt']={k:v for k,v in r.items() if k!='label'}
        t.js(Path(plan['predecessors']['promotion694']['result_path']),result)
        with patch.object(m,'ROOT',self.root),self.assertRaisesRegex(ValueError,'outside exact generation'):
            m.predecessors(m.Snapshot(),plan)

    def test_694_kernel_request_binding_rejected(self):
        plan,result=t.PredecessorChainTests.chain(self);g=plan['predecessors']['promotion694'];p=Path(result['commands'][-1]['receipt'])
        r=json.loads(p.read_text());q=json.loads(p.with_name('request.json').read_text())
        for row in (r,q):row['inputs'][g['request_path']]='0'*64
        t.js(p.with_name('request.json'),q);r['evidence_files']['request.json']=t.sha(p.with_name('request.json'));t.js(p,r)
        result['commands'][-1]['receipt_sha256']=t.sha(p);result['kernel_receipt']['receipt_sha256']=t.sha(p)
        t.js(Path(g['result_path']),result)
        with patch.object(m,'ROOT',self.root),self.assertRaisesRegex(ValueError,'original request'):
            m.predecessors(m.Snapshot(),plan)

    def test_late_collected_log_change_rejected(self):
        gate,out,col=self.gate();s=m.Snapshot();m.collected(s,gate);Path(gate['outer_log']).write_text('late change')
        with self.assertRaises(ValueError):s.finish()

    def test_late_collection_same_byte_alias_retarget_rejected(self):
        gate,out,col=self.gate();original=Path(gate['collection_path']);other=self.root/'same.json';other.write_bytes(original.read_bytes())
        alias=self.root/'alias.json';alias.symlink_to(original);gate['collection_path']=str(alias)
        s=m.Snapshot();m.collected(s,gate);alias.unlink();alias.symlink_to(other)
        with self.assertRaises(ValueError):s.finish()

    def test_proc_permission_error_refuses(self):
        t.GuardAndGroupTests.proc_row(self,123,123)
        with patch.object(Path,'read_text',side_effect=PermissionError('synthetic only')):
            with self.assertRaisesRegex(ValueError,'incomplete process observation'):
                m.scan_groups([{'pgrp':456}],self.root)

    def test_child_signal_exit_is_preserved_as_failure(self):
        paths,mock,exitcode=t.FailurePreservationTests.invoke(self,code=-9)
        out=json.loads((paths['OUT']/'outer-outcome.json').read_text())
        self.assertEqual(exitcode,1);self.assertEqual(out['producer_exit_code'],-9)
        self.assertEqual(out['status'],'launcher_refused_or_failed');self.assertTrue((paths['OUT']/'launch-failure.json').exists())

    def test_child_boolean_return_never_counts_as_zero(self):
        paths,mock,exitcode=t.FailurePreservationTests.invoke(self,code=False)
        self.assertEqual(exitcode,1);self.assertTrue((paths['OUT']/'launch-failure.json').exists())

    def test_destination_appearing_during_preflight_prevents_child(self):
        paths={k:self.root/k.lower() for k in ('ROOT','OUT','BUILD','EVIDENCE','LOG')};paths['ROOT'].mkdir()
        def fake_preflight(_):
            paths['LOG'].write_text('pre-existing bytes')
            return {'argv':['fake-never-executed']},{},{'full_port_complete':False,'proof_acceptance':False}
        with contextlib.ExitStack() as stack:
            for k,v in paths.items():stack.enter_context(patch.object(m,k,v))
            stack.enter_context(patch.object(m,'preflight',side_effect=fake_preflight))
            child=stack.enter_context(patch.object(m.subprocess,'call',side_effect=AssertionError('must not execute')))
            with self.assertRaises(SystemExit) as result:m.main()
        self.assertEqual(result.exception.code,1);self.assertFalse(child.called)
        self.assertEqual(paths['LOG'].read_text(),'pre-existing bytes')

suite=unittest.TestSuite([unittest.defaultTestLoader.loadTestsFromModule(t),unittest.defaultTestLoader.loadTestsFromTestCase(Independent)])
log=io.StringIO()
with contextlib.redirect_stdout(log):
    result=unittest.TextTestRunner(stream=log,verbosity=2).run(suite)
(OUT/'tests.log').write_text(log.getvalue())
(OUT/'tests.json').write_text(json.dumps({'schema':'hol100_outer_independent_fixture_review_v2','tests':result.testsRun,
    'author_tests_independently_rerun':26,'additional_independent_tests':14,'failures':len(result.failures),'errors':len(result.errors),
    'actual_preflight_executed':False,'real_processes_or_proof_tools_executed':False,'live_proof_prefix_native_or_proc_read':False,
    'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False,'execution_authorized':False},indent=2)+'\n')
print(json.dumps({'tests':result.testsRun,'failures':len(result.failures),'errors':len(result.errors)}))
raise SystemExit(not result.wasSuccessful())
