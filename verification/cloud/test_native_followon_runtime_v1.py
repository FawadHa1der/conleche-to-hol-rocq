#!/usr/bin/env python3
"""Synthetic tests only: real process, signal, lock and proc calls are blocked."""
import sys
sys.dont_write_bytecode=True
import copy
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest
from unittest.mock import patch,Mock
import fcntl

CLOUD=Path(__file__).parent
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
w=load('tested_raw_worker',CLOUD/'native_fixture_outcome_v1.py')
c=load('tested_preflight_coordinator',CLOUD/'native_followon_coordinator_v1.py')
r=w.r
CAT=r.protocol.read_pinned_catalogue()
PARENT={'pid':10,'ppid':1,'pgrp':10,'state':'S','start_ticks':100}
SELF={'pid':20,'ppid':10,'pgrp':20,'state':'S','start_ticks':200}
CHILD={'pid':30,'ppid':20,'pgrp':20,'state':'R','start_ticks':300}
PLAN_PATH=Path('/workspace/.proof-native/native-followon-plans-v1/synthetic.json')
PLAN_SHA='a'*64

def plan_fixture():
    controls={name:{'path':str(path),'sha256':r.sha(path)} for name,path in {
      'runner':CLOUD/'linux_job.py','worker':CLOUD/'native_fixture_outcome_v1.py',
      'runtime':CLOUD/'native_followon_runtime_v1.py','protocol':CLOUD/'native_followon_protocol_v1.py',
      'python':Path(sys.executable).resolve()}.items()}
    def desc(name):return {'path':'/workspace/.proof-native/native-followon-artifacts-v1/'+name,'sha256':'b'*64}
    p={'schema':'native_followon_single_job_plan_v1','job_id':'synthetic001','lane':'expected','entry':'checker','role':'native',
       'fixture_id':'e2e/indexed_vec.ndjson','binary':desc('checker'),'fixture':desc('indexed_vec.ndjson'),
       'elf_dependencies':[desc('libc.so')],'artifact_preflight':desc('artifact-audit.json'),
       'prerequisite_audits':{'conleche':desc('conleche-audit.json'),'conagua':desc('conagua-audit.json')},
       'controls':controls,'output':'/workspace/.proof-native/native-followon-attempts-v1/phase/synthetic001',
       'evidence':'/workspace/.proof-native/native-followon-jobs-v1/phase/synthetic001','cwd':str(r.ROOT),
       'cache_hit':False,'pin_variants':3,'catalogue_sha256':r.protocol.CATALOGUE_SHA,
       'proof_acceptance':False,'full_port_complete':False}
    p['inputs']={row['path']:row['sha256'] for row in [*controls.values(),p['binary'],p['fixture'],p['artifact_preflight'],
                                                    *p['elf_dependencies'],*p['prerequisite_audits'].values()]}
    p['inputs'][str(CLOUD/'native-followon-fixture-catalogue-v1.json')]=r.protocol.CATALOGUE_SHA
    p['child_argv']=r.expected_child(p);p['environment']=r.child_environment(Path(p['output']));p['policy']=r.profile(p,CAT)
    return p

def request_fixture(p):
    return {'schema':1,'status':'not_started','command':r.worker_argv(p,PLAN_PATH,PLAN_SHA),'cwd':str(r.ROOT),
            'inputs':r.expected_inputs(p,PLAN_PATH,PLAN_SHA),'expected_outputs':r.expected_outputs(p),
            'policy':r.outer_policy(p,CAT),'runner_sha256':r.RUNNER_SHA,'executable':p['controls']['python']}

class SyntheticRuntimeTests(unittest.TestCase):
    def setUp(self):
        blocked=lambda *a,**kw:(_ for _ in ()).throw(AssertionError('real process/lock/proc operation blocked'))
        self.blocks=[]
        for target in ('subprocess.Popen','subprocess.run','subprocess.check_output','os.fork','os.kill','os.killpg',
                       'os.waitid','os.waitpid','os.pidfd_open','signal.pidfd_send_signal','fcntl.flock'):
            guard=patch(target,side_effect=blocked);guard.start();self.blocks.append(guard)
        for module in (r,c.r):
            for name in ('processes','process_info'):
                guard=patch.object(module,name,side_effect=blocked);guard.start();self.blocks.append(guard)
        guard=patch.object(c,'reaudit',side_effect=blocked);guard.start();self.blocks.append(guard)
    def tearDown(self):
        for guard in reversed(self.blocks):guard.stop()

    def test_fixed_plan_and_argv(self):
        p=plan_fixture();r.validate_plan(p,PLAN_PATH,PLAN_SHA,CAT,CLOUD/'native_fixture_outcome_v1.py')
        argv=r.runner_argv(p,PLAN_PATH,PLAN_SHA)
        self.assertEqual(argv.count('--'),1)
        self.assertIn('--reserve-gib',argv)
        self.assertEqual(p['policy']['timeout_seconds'],330)
        self.assertEqual(p['policy']['reserve_bytes'],7*1024**3)

    def test_plan_child_or_environment_redirect_rejected(self):
        for kind in ('argv','env','reserve','inputs','catalogue','control','audit'):
            p=plan_fixture()
            if kind=='argv':p['child_argv'].append('--jobs=8')
            elif kind=='env':p['environment']['LD_PRELOAD']='/bad'
            elif kind=='reserve':p['policy']['reserve_bytes']=2*1024**3
            elif kind=='inputs':p['inputs'].pop(p['binary']['path'])
            elif kind=='catalogue':p['inputs'].pop(str(CLOUD/'native-followon-fixture-catalogue-v1.json'))
            elif kind=='control':p['controls']['runtime']['sha256']='0'*64
            else:p['prerequisite_audits'].pop('conagua')
            with self.subTest(kind=kind),self.assertRaises(ValueError):r.validate_plan(p,PLAN_PATH,PLAN_SHA,CAT,CLOUD/'native_fixture_outcome_v1.py')

    def test_special_and_broader_profiles(self):
        p=plan_fixture()
        for fid,seconds in [(sorted(r.protocol.LOOPS)[0],10),(r.protocol.ABNORMAL,900)]:
            p['fixture_id']=fid;self.assertEqual(r.profile(p,CAT)['child_timeout_seconds'],seconds)
        p.update(lane='broader',entry='check_np',role='reference')
        self.assertEqual(r.profile(p,CAT)['child_timeout_seconds'],120)
        self.assertEqual(r.expected_child(p)[2:],['--no-prelude','--pins=3'])
        p.update(role='native');self.assertEqual(r.profile(p,CAT)['child_timeout_seconds'],60)

    def test_parent_exact_contract(self):
        p=plan_fixture();argv=r.runner_argv(p,PLAN_PATH,PLAN_SHA);req=request_fixture(p)
        result=r.verify_parent_snapshot(p,PLAN_PATH,PLAN_SHA,CAT,argv,PARENT,SELF,(8,1,123),
                                       '1: FLOCK ADVISORY WRITE 10 08:01:123 0 EOF',req)
        self.assertEqual(result['runner_pid'],10)

    def test_parent_duplicate_abbreviation_equal_forms_rejected(self):
        p=plan_fixture();base=r.runner_argv(p,PLAN_PATH,PLAN_SHA)
        for additions in (['--reserve-gib','2'],['--reserve-gib=2'],['--reserve-g=2']):
            argv=base.copy();argv[argv.index('--'):argv.index('--')]=additions
            with self.assertRaises(ValueError):r.verify_parent_snapshot(p,PLAN_PATH,PLAN_SHA,CAT,argv,PARENT,SELF,(8,1,123),
              '1: FLOCK ADVISORY WRITE 10 08:01:123 0 EOF',request_fixture(p))

    def test_wrong_owner_lock_request_policy_or_inputs_rejected(self):
        p=plan_fixture()
        for kind in ('owner','inode','policy','input','output','command'):
            req=request_fixture(p);locks='1: FLOCK ADVISORY WRITE 10 08:01:123 0 EOF'
            if kind=='owner':locks=locks.replace('WRITE 10','WRITE 11')
            elif kind=='inode':locks=locks.replace(':123',':124')
            elif kind=='policy':req['policy']['reserve_bytes']=2*1024**3
            elif kind=='input':req['inputs'].pop(p['binary']['path'])
            elif kind=='output':req['expected_outputs'].pop()
            else:req['command'].append('--extra')
            with self.subTest(kind=kind),self.assertRaises(ValueError):r.verify_parent_snapshot(p,PLAN_PATH,PLAN_SHA,CAT,
                r.runner_argv(p,PLAN_PATH,PLAN_SHA),PARENT,SELF,(8,1,123),locks,req)

    def test_descendant_gate_rejects_alive_zombie_adopted_escape(self):
        base={10:PARENT,20:SELF,30:CHILD}
        self.assertEqual(len(r.descendant_gate(base,PARENT,SELF,CHILD)),2)
        for state,ppid,pgrp in [('S',30,20),('Z',30,20),('Z',10,20),('S',10,99),('S',999,20)]:
            table={**base,40:{'pid':40,'ppid':ppid,'pgrp':pgrp,'state':state,'start_ticks':400}}
            with self.subTest(state=state,ppid=ppid,pgrp=pgrp),self.assertRaises(ValueError):r.descendant_gate(table,PARENT,SELF,CHILD)

    def test_descendant_identity_reuse_rejected(self):
        table={10:PARENT,20:SELF,30:{**CHILD,'start_ticks':999}}
        with self.assertRaises(ValueError):r.descendant_gate(table,PARENT,SELF,CHILD)

    def test_ambient_override_rejected_without_dump(self):
        for name in ('LD_PRELOAD','CON_LECHE_TESTS','LEAN_NUM_THREADS','PINDUMP_BINARY','MAKEFLAGS','CA_PINS'):
            with self.subTest(name=name),self.assertRaises(ValueError):r.reject_overrides({name:'hidden-value'})
        r.reject_overrides({'PATH':'ambient path ignored','UNRELATED_TOKEN':'not recorded'})

    def test_symlink_input_and_output_ancestors_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            base=Path(directory);(base/'real').mkdir();(base/'link').symlink_to(base/'real',target_is_directory=True)
            with self.assertRaises(ValueError):r.safe(base/'link'/'out')

    def test_import_executes_only_the_hashed_snapshot(self):
        trusted=b'value="trusted"\n';untrusted=b'raise RuntimeError("untrusted executed")\n'
        digest=r.protocol.sha_bytes(trusted)
        with patch.object(Path,'read_bytes',side_effect=[trusted,untrusted]) as reads,patch.object(r,'sha',return_value=digest):
            module=r.load_pinned('synthetic_snapshot',Path('/unused/source.py'),digest)
        self.assertEqual(module.value,'trusted')
        self.assertEqual(reads.call_count,1)

    def test_metadata_snapshot_hash_is_the_parsed_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'metadata.json';path.write_bytes(b'{"a":1}')
            digest=r.sha(path)
            self.assertEqual(r.protocol.strict_json(r.read_verified(path,digest)),{'a':1})
            path.write_bytes(b'{"a":2}')
            with self.assertRaises(ValueError):r.read_verified(path,digest)

    def test_log_descriptor_identity_rejects_same_byte_replacement(self):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'stdout.bin'
            with path.open('x+b') as stream:
                stream.write(b'accept\n');stream.flush()
                raw,row=w.captured_log(stream,path)
                self.assertEqual(raw,b'accept\n');self.assertEqual(row['sha256'],r.protocol.sha_bytes(raw))
                path.rename(Path(directory)/'saved');path.write_bytes(b'accept\n')
                with self.assertRaisesRegex(ValueError,'original exclusive file descriptor'):w.captured_log(stream,path)

    def test_unexpected_output_and_replaced_environment_directory_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            output=Path(directory)/'job';output.mkdir()
            for name in ('home','tmp','cache','config'):(output/name).mkdir()
            for name in ('stdout.bin','stderr.bin'):(output/name).touch()
            identities={name:((output/name).stat().st_dev,(output/name).stat().st_ino) for name in ('home','tmp','cache','config')}
            w.output_layout(output,identities)
            (output/'extra').write_text('unexpected')
            with self.assertRaisesRegex(ValueError,'unexpected or missing'):w.output_layout(output,identities)
            (output/'extra').unlink();(output/'tmp').rename(Path(directory)/'old-tmp');(output/'tmp').mkdir()
            with self.assertRaisesRegex(ValueError,'directory replaced'):w.output_layout(output,identities)

    def test_missing_prerequisite_fails_before_output_or_process(self):
        with patch.object(Path,'mkdir',side_effect=AssertionError('output creation forbidden')):
            with self.assertRaisesRegex(ValueError,'both actual default-build audits required'):
                c.prepare({},Path('/workspace/.proof-native/native-followon-preflight-v1/not-created'))

    def test_missing_conagua_path_prevents_any_reaudit(self):
        conleche=CLOUD/'evidence/native-conleche-actual-review-v2/actual-audit.json'
        descriptors={'conleche':{'path':str(conleche),'sha256':r.protocol.CONLECHE_AUDIT_SHA},
                     'conagua':{'path':'/workspace/.proof-native/nonexistent-conagua-audit-synthetic','sha256':'a'*64}}
        with patch.object(Path,'mkdir',side_effect=AssertionError('output creation forbidden')):
            with self.assertRaises(FileNotFoundError):c.prepare(descriptors,Path('/workspace/.proof-native/native-followon-preflight-v1/not-created'))

    def test_failed_actual_reaudit_prevents_output(self):
        with (patch.object(c,'prerequisites',side_effect=ValueError('auditor mismatch')),
              patch.object(Path,'mkdir',side_effect=AssertionError('output creation forbidden'))):
            with self.assertRaisesRegex(ValueError,'auditor mismatch'):c.prepare({},Path('/workspace/.proof-native/native-followon-preflight-v1/not-created'))

    def simulate_child(self,code,timed=False,extra=None):
        state={'reaped':False};proc=Mock(pid=30)
        def reap():state['reaped']=True;return code
        proc.wait.side_effect=reap
        def snapshot():
            table={10:PARENT,20:SELF}
            if not state['reaped']:table[30]=CHILD
            if extra is not None:table[40]=extra
            return table
        p=plan_fixture();p['policy']['child_timeout_seconds']=10
        times=iter([0,10.1,10.2]) if timed else iter([0,0.01])
        with tempfile.TemporaryDirectory() as directory:
            p['output']=directory
            with ((Path(directory)/'out').open('xb') as stdout,(Path(directory)/'err').open('xb') as stderr,
                 patch.object(w.subprocess,'Popen',return_value=proc) as spawn,
                 patch.object(w.r,'process_info',side_effect=[CHILD,{**CHILD,'state':'Z'}]),
                 patch.object(w.r,'processes',side_effect=snapshot),
                 patch.object(w.os,'pidfd_open',return_value=777),patch.object(w.os,'close') as close,
                 patch.object(w.signal,'pidfd_send_signal') as kill,
                 patch.object(w,'child_exited',side_effect=[False,True] if timed else [True]),
                 patch.object(w.time,'monotonic',side_effect=lambda:next(times)),patch.object(w.time,'sleep')):
                result=w.execute_child(p,PARENT,SELF,stdout,stderr)
                self.assertIs(spawn.call_args.kwargs['start_new_session'],False)
                self.assertEqual(spawn.call_count,1)
                self.assertEqual(kill.call_count,1 if timed else 0)
                close.assert_called_once_with(777)
                return result

    def test_raw_nonzero_exit_is_recorded_not_verdict(self):
        result=self.simulate_child(3)
        self.assertEqual(result['return_code'],3)
        self.assertEqual(result['termination'],'exited')
        self.assertIs(result['timer_fired'],False)
        self.assertEqual(result['after_reap'],[SELF])

    def test_expected_child_timer_records_actual_signal(self):
        result=self.simulate_child(-9,True)
        self.assertEqual(result['termination'],'fixture_timeout')
        self.assertEqual(result['return_code'],-9)
        self.assertEqual(result['timer_action']['target_start_ticks'],300)

    def test_timer_race_does_not_convert_accept_into_expected_timeout(self):
        with self.assertRaisesRegex(ValueError,'timer raced'):self.simulate_child(0,True)

    def test_extra_zombie_causes_worker_failure_not_success(self):
        extra={'pid':40,'ppid':10,'pgrp':20,'state':'Z','start_ticks':400}
        with self.assertRaisesRegex(ValueError,'unexpected live OR zombie'):self.simulate_child(0,False,extra)

    def test_worker_prepare_failure_never_creates_output(self):
        with (patch.object(w,'prepare',side_effect=ValueError('missing actual conagua')),
              patch.object(Path,'mkdir',side_effect=AssertionError('output creation forbidden'))):
            with self.assertRaisesRegex(ValueError,'missing actual conagua'):w.run(PLAN_PATH,PLAN_SHA)

    def test_coordinator_has_no_native_dispatch_and_preserves_boundaries(self):
        self.assertNotIn('subprocess',Path(c.__file__).read_text())
        self.assertEqual(len(c.PHASES),8)
        self.assertEqual(set(c.PHASES[-1]['depends']),{'conagua_additional_helpers_and_freshness','committed_regenerated_elf','fresh_fixture_staging'})

if __name__=='__main__':unittest.main()
