"""Pure con-agua completion/resource/package/cache regressions. No live build reads."""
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
SOURCE = Path(__file__).with_name('review_native_conagua.py')
spec = importlib.util.spec_from_file_location('native_conagua_review', SOURCE)
review = importlib.util.module_from_spec(spec)
spec.loader.exec_module(review)
GIB = 1024**3

class PureAuditTests(unittest.TestCase):
    def setUp(self):
        for target in ('subprocess.Popen', 'fcntl.flock'):
            blocker = patch(target, side_effect=AssertionError('no real process or lock permitted'))
            blocker.start()
            self.addCleanup(blocker.stop)
        self.base_policy = copy.deepcopy(review.common.POLICY)
        self.addCleanup(lambda: self.assertEqual(review.common.POLICY, self.base_policy))

    def receipt(self):
        return {'schema': 1, 'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None,
                'finished_utc': '2026-12-04T00:00:00+00:00', 'proof_acceptance': False,
                'full_port_complete': False, 'runner_sha256': review.RUNNER_SHA}

    def phase(self):
        return {'schema': 1, 'status': 'default_build_passed_not_port_accepted', 'phase': 'conagua',
                'worker_sha256': review.WORKER_SHA, 'proof_acceptance': False, 'full_port_complete': False,
                'warning_review_required': False}

    def test_success_gates_are_execution_only(self):
        review.completed_receipt_gate(self.receipt())
        review.completed_phase_gate(self.phase())

    def test_receipt_and_phase_wrong_primitive_or_failure_refused(self):
        for key,value in [('schema', True), ('exit_code', False), ('status', 'running'), ('failure', 'rss'),
                          ('proof_acceptance', 0), ('full_port_complete', True), ('finished_utc', '')]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                review.completed_receipt_gate({**self.receipt(), key:value})
        for key,value in [('phase', 'conleche'), ('schema', True), ('worker_sha256', '0'*64),
                          ('warning_review_required', 0), ('proof_acceptance', 0), ('status', 'building')]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                review.completed_phase_gate({**self.phase(), key:value})

    def test_incomplete_receipt_cannot_read_outputs_or_load_worker(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'receipt.json';path.write_text(json.dumps({**self.receipt(), 'status':'running'}))
            original=review.read
            def guarded(p):
                self.assertEqual(Path(p), path, 'no other evidence/build read is permitted')
                return original(p)
            with patch.object(review, 'canonical_receipt_path', return_value=path), \
                    patch.object(review, 'read', side_effect=guarded), \
                    patch.object(review, 'load_module', side_effect=AssertionError('worker import forbidden')):
                with self.assertRaisesRegex(ValueError, 'not completed'): review.audit(path, review.sha(path))

    def test_bad_anchor_or_changed_common_stops_before_receipt_read(self):
        for value in (None, '', 'a'*63, 'A'*64):
            with patch.object(review, 'canonical_receipt_path', side_effect=AssertionError('no evidence read')):
                with self.assertRaises(ValueError): review.audit(Path('/no-live-build'), value)
        with patch.object(review, 'COMMON_SHA', '0'*64), \
                patch.object(review, 'canonical_receipt_path', side_effect=AssertionError('no evidence read')):
            with self.assertRaisesRegex(ValueError, 'common auditor changed'): review.audit(Path('/no-live-build'), 'a'*64)

    def test_strict_json_refuses_duplicate_or_nonfinite_records(self):
        for value in ('{"x":1,"x":2}', '{"x":NaN}', '{"x":Infinity}', '{"x":1e999}'):
            with self.assertRaises(ValueError): review.strict_json(value)

    def test_receipt_must_be_exact_conagua_evidence_root(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);agua=root/'conagua';leche=root/'conleche'
            attempt=leche/('20261204T010203-'+'a'*32);attempt.mkdir(parents=True);agua.mkdir()
            path=attempt/'receipt.json';path.write_text('{}')
            with self.assertRaisesRegex(ValueError, 'outside the planned'): review.canonical_receipt_path(path, agua)
            other=attempt/'other.json';other.write_text('{}')
            with self.assertRaisesRegex(ValueError, 'canonical receipt.json'): review.canonical_receipt_path(other, leche)

    def test_complete_conagua_policy_and_common_immutability(self):
        review.check_policy(copy.deepcopy(review.POLICY))
        self.assertEqual((review.POLICY['rss_cap_bytes'], review.POLICY['timeout_seconds'], review.POLICY['reserve_bytes']),
                         (16*GIB,43200,7*GIB))
        self.assertEqual(review.common.POLICY['rss_cap_bytes'], 12*GIB)
        for key,value in [('rss_cap_bytes',12*GIB),('timeout_seconds',28800),('reserve_bytes',2*GIB),
                          ('sampling_seconds', True),('admission','none'),('live','none'),('warning','')]:
            with self.subTest(key=key), self.assertRaises(ValueError): review.check_policy({**review.POLICY,key:value})

    def test_anchored_raw_request_policy_and_helper_result_are_exact(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'receipt.json';selected={'policy':copy.deepcopy(review.POLICY)};path.write_text(json.dumps(selected))
            raw=copy.deepcopy(selected);raw['policy']['rss_cap_bytes']=12*GIB
            (path.parent/'request.json').write_text(json.dumps(raw))
            helper=types.SimpleNamespace(command_record=lambda *args:{'receipt_sha256':review.sha(path)},verify_command=lambda *args:selected)
            with self.assertRaisesRegex(ValueError,'raw request'): review.verify_anchored_command(helper,path,review.sha(path),selected)
            helper.verify_command=lambda *args:raw
            with self.assertRaisesRegex(ValueError,'different receipt'): review.verify_anchored_command(helper,path,review.sha(path),selected)

    def manifests(self):
        profile={'commit':'a'*40,'origin':'https://example.test/Kraken'}
        project={'version':'1.3.0','packagesDir':'.lake/packages','packages':[{'url':profile['origin'],'type':'git',
            'subDir':None,'scope':'','rev':profile['commit'],'name':'Kraken','manifestFile':'lake-manifest.json',
            'inputRev':profile['commit'],'inherited':False,'configFile':'lakefile.toml'}],
            'name':'ConAgua','lakeDir':'.lake','fixedToolchain':False}
        kraken={'version':'1.1.0','packagesDir':'.lake/packages','packages':[],'name':'Kraken','lakeDir':'.lake'}
        return project,kraken,profile

    def test_exact_package_manifests(self):
        review.package_manifest_gate(*self.manifests())
        for key,value in [('name','Other'),('rev','b'*40),('url','https://changed.test'),('inputRev','b'*40),('inherited',0)]:
            p,k,profile=self.manifests();p['packages'][0][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):review.package_manifest_gate(p,k,profile)
        p,k,profile=self.manifests();p['packages'].append(copy.deepcopy(p['packages'][0]))
        with self.assertRaises(ValueError):review.package_manifest_gate(p,k,profile)
        p,k,profile=self.manifests();k['packages']=[{'name':'Transitive'}]
        with self.assertRaises(ValueError):review.package_manifest_gate(p,k,profile)

    def targets(self):
        modules=['ConAgua.Fixture%04d'%n for n in range(1721)]
        paths=sorted(['lib/lean/'+n.replace('.','/')+s for n in modules for s in ('.olean','.ilean','.trace')]+
                     ['ir/'+n.replace('.','/')+'.c' for n in modules])
        return {'modules':modules,'required_files':paths}

    def test_exact_1721_module_6884_baseline_target_contract(self):
        row=self.targets();review.target_contract_gate(row,review.TARGETS)
        for field in ('modules','required_files'):
            bad=copy.deepcopy(row);bad[field].pop()
            with self.assertRaises(ValueError):review.target_contract_gate(bad,review.TARGETS)
        bad=copy.deepcopy(row);bad['required_files'][0]='wrong-facet'
        with self.assertRaisesRegex(ValueError,'facets'):review.target_contract_gate(bad,review.TARGETS)
        with self.assertRaises(ValueError):review.target_contract_gate(row,review.TARGETS[:-1])

    def test_commands_use_exact_isolated_python_wrapper_and_freshness(self):
        project=Path('/synthetic/con-agua');python='/synthetic/python3'
        build=review.command_argv(python,project,'build',review.TARGETS)
        fresh=review.command_argv(python,project,'freshness',review.TARGETS)
        self.assertEqual(build[:4],[python,'-I','-B',str(project/'scripts/lake')])
        self.assertEqual(build[4:8],['--no-cache','--rehash','--verbose','build'])
        self.assertEqual(fresh[4:8],['--no-cache','--no-build','--rehash','build'])
        with self.assertRaises(ValueError):review.command_argv(python,project,'build',review.common.POLICY)

    def artifacts(self):
        return {'files':{'project':{},'Kraken':{},'warning_log_store':{}}}

    def test_cold_cache_only_allows_logs_and_exact_artifact_owners(self):
        review.cache_layout_gate(self.artifacts(),[],False)
        row=self.artifacts();row['files']['warning_log_store']['logs/ConAgua/'+'a'*16+'.json']={}
        review.cache_layout_gate(row,['logs'],False)
        for names,stage in [(['logs','artifacts'],False),(['outputs'],False),(['logs'],True)]:
            with self.assertRaises(ValueError):review.cache_layout_gate(row,names,stage)
        row=self.artifacts();del row['files']['Kraken']
        with self.assertRaises(ValueError):review.cache_layout_gate(row,[],False)
        row=self.artifacts();row['files']['warning_log_store']['logs/../map.json']={}
        with self.assertRaises(ValueError):review.cache_layout_gate(row,['logs'],False)

    def warning(self):
        entry={'level':'warning','message':'unused variable'}
        trace={'depHash':'a'*16,'synthetic':False,'log':[{'level':'trace','message':'command'},entry]}
        return 'logs/ConAgua/'+'a'*16+'.json',{'module':'ConAgua/Fixture.lean','log':[entry]},trace

    def test_warning_store_binds_real_trace_hash_module_and_log(self):
        path,row,trace=self.warning();self.assertEqual(review.warning_store_gate(path,row,trace)[0]['classification'],'warning_requires_human_scope_review')
        for key,value in [('depHash','b'*16),('synthetic',True),('log',[])]:
            path,row,trace=self.warning();trace[key]=value
            with self.assertRaises(ValueError):review.warning_store_gate(path,row,trace)
        path,row,trace=self.warning();row['module']='../../escape.lean'
        with self.assertRaises(ValueError):review.warning_store_gate(path,row,trace)

    def test_forged_warning_classification_cannot_hide_error_or_sorry(self):
        for entry,wanted in [({'level':'error','message':'failed'},'error_requires_failure'),
                             ({'level':'warning','message':"declaration uses 'sorry'"},'admitted_declaration_requires_failure')]:
            entry['classification']='warning_requires_human_scope_review'
            trace={'depHash':'a'*16,'synthetic':False,'log':[entry]}
            rows=review.warning_store_gate('logs/ConAgua/'+'a'*16+'.json',{'module':'ConAgua.lean','log':[entry]},trace)
            self.assertEqual(rows[0]['classification'],wanted)

    def memory(self):
        return {'host_total_bytes':40*GIB,'host_available_bytes':24*GIB,'effective_headroom_bytes':24*GIB,
            'cgroups':[{'path':'/sys/fs/cgroup','usage_bytes':8*GIB,'limits_bytes':{'memory.max':32*GIB,'memory.high':None},
                       'events':{'oom':0,'oom_kill':0,'oom_group_kill':0}}]}

    def resources(self):
        admission,final=self.memory(),self.memory()
        samples=[{'elapsed_seconds':t,'memory':self.memory(),'members':[{'pid':10,'ppid':9,'pgrp':10,'start_ticks':1,'rss_bytes':GIB}]}
                 for t in (1,30000)]
        receipt={'elapsed_seconds':31000,'sampled_peak_group_rss_bytes':GIB,'minimum_headroom_bytes':24*GIB,
                 'leader':{'pid':10,'ppid':9,'pgrp':10,'start_ticks':1}}
        return receipt,admission,final,samples

    def test_valid_conagua_elapsed_beyond_conleche_limit(self):
        review.resource_history_gate(*self.resources())

    def test_admission_requires_23_gib_not_19(self):
        r,a,f,s=self.resources();a['host_available_bytes']=22*GIB;a['effective_headroom_bytes']=22*GIB
        with self.assertRaisesRegex(ValueError,'admission'):review.resource_history_gate(r,a,f,s)

    def test_resource_failures_oom_bounds_summaries_and_order(self):
        mutations=[lambda r,a,f,s:r.update(elapsed_seconds=43201),
            lambda r,a,f,s:s[1].update(elapsed_seconds=0.5),lambda r,a,f,s:s[1].update(elapsed_seconds=32000),
            lambda r,a,f,s:s[0]['memory']['cgroups'][0]['events'].update(oom=1),
            lambda r,a,f,s:s[0]['memory'].update(cgroups=[]),lambda r,a,f,s:s[0]['members'][0].update(pgrp=11),
            lambda r,a,f,s:s[0]['members'][0].update(rss_bytes=True),
            lambda r,a,f,s:r.update(sampled_peak_group_rss_bytes=GIB+1),
            lambda r,a,f,s:r.update(minimum_headroom_bytes=25*GIB),lambda r,a,f,s:s[0]['members'].append(copy.deepcopy(s[0]['members'][0]))]
        for index,mutate in enumerate(mutations):
            args=self.resources();mutate(*args)
            with self.subTest(index=index),self.assertRaises(ValueError):review.resource_history_gate(*args)

    def test_exact_sample_cap_and_reserve_not_only_receipt_summaries(self):
        r,a,f,s=self.resources();s[0]['members'][0]['rss_bytes']=17*GIB;r['sampled_peak_group_rss_bytes']=17*GIB
        with self.assertRaisesRegex(ValueError,'RSS exceeded'):review.resource_history_gate(r,a,f,s)
        r,a,f,s=self.resources();s[0]['memory']['cgroups'][0]['usage_bytes']=26*GIB
        s[0]['memory']['effective_headroom_bytes']=6*GIB;r['minimum_headroom_bytes']=6*GIB
        with self.assertRaisesRegex(ValueError,'reserve violated'):review.resource_history_gate(r,a,f,s)

if __name__=='__main__':unittest.main(verbosity=2)
