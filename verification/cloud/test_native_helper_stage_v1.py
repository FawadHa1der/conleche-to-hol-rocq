#!/usr/bin/env python3
"""Pure/synthetic tests: real Git/audit/process/lock/tool scans are blocked."""
import sys
sys.dont_write_bytecode=True
import copy
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch,Mock

CLOUD=Path(__file__).parent
def load(name,filename):
    spec=importlib.util.spec_from_file_location(name,CLOUD/filename)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
w=load('test_stage_worker','stage_native_helpers_v1.py')
p=load('test_stage_coordinator','prepare_native_helper_stage_v1.py')
a=load('test_stage_auditor','review_native_helper_stage_v1.py')
c=w.c
PLAN=c.PLANS/'synthetic.json';DIGEST='a'*64
PARENT={'pid':10,'ppid':1,'pgrp':10,'state':'S','start_ticks':100}
OWN={'pid':20,'ppid':10,'pgrp':20,'state':'S','start_ticks':200}
CHILD={'pid':30,'ppid':20,'pgrp':20,'state':'R','start_ticks':300}

def fixture():
    controls={name:{'path':str(path),'sha256':'b'*64} for name,path in {
        'python':Path(sys.executable).resolve(),'git':Path('/usr/bin/git'),
        'git_core':Path('/usr/lib/git-core/git'),'shell':Path('/usr/bin/dash')}.items()}
    plan={'schema':'native_helper_source_stage_plan_v1','run_id':'synthetic001',
          'run':str(c.RUNS/'synthetic001'),'evidence':str(c.JOBS/'synthetic001'),'cwd':str(c.ROOT),
          'policy':c.stage_policy(),'targets':copy.deepcopy(c.TARGETS),'initial_project_artifact_reuse_count':0,
          'controls':controls,'default_audits':{name:{'path':str(c.PROOF/(name+'-actual-audit-synthetic.json')),'sha256':'c'*64}
                                             for name in ('conleche','conagua')},
          'origin_git_configs':{name:{'path':str(path/'.git/config'),'sha256':'d'*64} for name,path in c.origins().items()},
          'helper_builds_started':False,'proof_acceptance':False,'full_port_complete':False}
    plan['inputs']=c.metadata_inputs()
    for row in [*controls.values(),*plan['default_audits'].values(),*plan['origin_git_configs'].values()]:
        plan['inputs'][row['path']]=row['sha256']
    return plan

def request(plan):
    return {'schema':1,'status':'not_started','command':c.worker_argv(plan,PLAN,DIGEST),'cwd':str(c.ROOT),
            'inputs':c.inputs(plan,PLAN,DIGEST),'expected_outputs':c.outputs(plan),'policy':c.stage_policy(),
            'runner_sha256':c.FROZEN['linux_job.py'],'executable':plan['controls']['python']}

def memory():
    return {'host_total_bytes':64*1024**3,'host_available_bytes':32*1024**3,
            'effective_headroom_bytes':24*1024**3,'cgroups':[{'path':'/sys/fs/cgroup','usage_bytes':8*1024**3,
                'limits_bytes':{'memory.max':32*1024**3,'memory.high':None},
                'events':{'oom':0,'oom_kill':0,'oom_group_kill':0}}]}

def resources():
    mem=memory();samples=[{'elapsed_seconds':0.1,'memory':copy.deepcopy(mem),
                         'members':[{**OWN,'rss_bytes':1024}]}]
    receipt={'policy':c.stage_policy(),'elapsed_seconds':0.2,'leader':OWN,
             'sampled_peak_group_rss_bytes':1024,'minimum_headroom_bytes':24*1024**3}
    return receipt,mem,samples,copy.deepcopy(mem)

def synthetic_metadata(module):
    # Keep complete path-set tests without reading either distribution inventory
    # container, much less any installed Lean binary/library bytes.
    result={str(CLOUD/name):digest for name,digest in module.FROZEN.items()}
    for name in module.NEW_FILES:result[str(CLOUD/name)]='e'*64
    result[str(CLOUD/'native-helper-isolation-source-plan-v1.json')]='e'*64
    for name in ('conleche','conagua','Kraken'):
        item=module.profile(name);stem='kraken' if name=='Kraken' else item['project']
        result[str(module.SOURCE/(stem+'-source-inventory.json'))]=item['source_sha']
    result[str(module.TOOLS/'receipt.json')]=module.core.INSTALL_RECEIPT_SHA
    for name in ('conleche','conagua'):result[str(module.TOOLS/(name+'-inventory.json.gz'))]='e'*64
    return result

class SyntheticStageTests(unittest.TestCase):
    def setUp(self):
        blocked=lambda *a,**kw:(_ for _ in ()).throw(AssertionError('real process/audit/lock/tool scan blocked'))
        self.guards=[]
        for target in ('subprocess.Popen','subprocess.run','subprocess.check_output','os.fork','os.kill','os.killpg',
                       'os.waitid','os.waitpid','os.pidfd_open','fcntl.flock'):
            guard=patch(target,side_effect=blocked);guard.start();self.guards.append(guard)
        for module in (w.c,p.c,a.c):
            guard=patch.object(module,'metadata_inputs',side_effect=lambda module=module:synthetic_metadata(module));guard.start();self.guards.append(guard)
            for obj,name in ((module.core,'git'),(module,'tool_state'),(module.defaults,'reaudit'),
                             (module.r,'process_info'),(module.r,'processes')):
                guard=patch.object(obj,name,side_effect=blocked);guard.start();self.guards.append(guard)
    def tearDown(self):
        for guard in reversed(self.guards):guard.stop()

    def test_exact_plan_and_runner(self):
        plan=fixture();self.assertEqual(c.validate_plan(plan,PLAN,DIGEST)[0],c.RUNS/'synthetic001')
        argv=c.runner_argv(plan,PLAN,DIGEST)
        self.assertEqual(argv.count('--'),1);self.assertIn('--rss-gib',argv)
        self.assertEqual(plan['policy']['reserve_bytes'],7*1024**3)

    def test_plan_rejects_missing_default_or_changed_scope(self):
        for kind in ('audit','root','policy','targets','reuse','reusebool','control','input','config'):
            plan=fixture()
            if kind=='audit':plan['default_audits'].pop('conagua')
            elif kind=='root':plan['run']=str(c.PROTECTED/'con-agua')
            elif kind=='policy':plan['policy']['rss_cap_bytes']*=2
            elif kind=='targets':plan['targets']['conagua'].pop()
            elif kind=='reuse':plan['initial_project_artifact_reuse_count']=1
            elif kind=='reusebool':plan['initial_project_artifact_reuse_count']=False
            elif kind=='control':plan['controls']['git']['path']='/tmp/git'
            elif kind=='input':plan['inputs'].pop(str(CLOUD/'linux_job.py'))
            else:plan['origin_git_configs']['conleche']['path']='/tmp/config'
            with self.subTest(kind=kind),self.assertRaises(ValueError):c.validate_plan(plan,PLAN,DIGEST)

    def test_parent_contract_exact_and_altered_options(self):
        plan=fixture();argv=c.runner_argv(plan,PLAN,DIGEST);locks='1: FLOCK ADVISORY WRITE 10 08:01:123 0 EOF'
        result=c.parent_snapshot(plan,PLAN,DIGEST,argv,PARENT,OWN,(8,1,123),locks,request(plan))
        self.assertEqual(result['worker_pid'],20)
        for extra in (['--reserve-gib','2'],['--reserve-gib=2'],['--reserve-g=2']):
            altered=argv.copy();altered[altered.index('--'):altered.index('--')]=extra
            with self.assertRaises(ValueError):c.parent_snapshot(plan,PLAN,DIGEST,altered,PARENT,OWN,(8,1,123),locks,request(plan))

    def test_parent_wrong_lock_raw_input_or_policy(self):
        plan=fixture();argv=c.runner_argv(plan,PLAN,DIGEST)
        for kind in ('lock','input','policy','command','boolschema'):
            req=request(plan);locks='1: FLOCK ADVISORY WRITE 10 08:01:123 0 EOF'
            if kind=='lock':locks=locks.replace('WRITE 10','WRITE 11')
            elif kind=='input':req['inputs'].pop(str(CLOUD/'linux_job.py'))
            elif kind=='policy':req['policy']['reserve_bytes']=0
            elif kind=='command':req['command'].append('--unexpected')
            else:req['schema']=True
            with self.subTest(kind=kind),self.assertRaises(ValueError):c.parent_snapshot(plan,PLAN,DIGEST,argv,PARENT,OWN,(8,1,123),locks,req)

    def test_worker_missing_actual_audit_prevents_write_tool_scan_and_git(self):
        plan=fixture()
        with tempfile.TemporaryDirectory() as directory:
            plan['run']=str(Path(directory)/'never-created')
            with (patch.object(c,'read_plan',return_value=(plan,PLAN)),patch.object(c,'inputs',return_value={}),
                  patch.object(c,'verify_git_tools'),patch.object(w,'parent_contract',return_value=(PARENT,OWN,{})),
                  patch.object(c,'prerequisite_gate',side_effect=ValueError('missing actual conagua')),
                  patch.object(Path,'mkdir',side_effect=AssertionError('no writes before actual audit')),
                  patch.object(w,'origin_state',side_effect=AssertionError('no origin probes before actual audit'))):
                with self.assertRaisesRegex(ValueError,'missing actual conagua'):w.run(PLAN,DIGEST)

    def test_prerequisites_missing_conagua_never_replay_either_default(self):
        plan=fixture();plan['default_audits'].pop('conagua')
        with self.assertRaisesRegex(ValueError,'both actual default-build audits'):c.prerequisite_gate(plan)

    def test_coordinator_never_creates_outputs(self):
        plan=fixture()
        with (patch.object(p.c,'read_plan',return_value=(plan,PLAN)),patch.object(p.c,'inputs',return_value={}),
              patch.object(p.c,'verify_git_tools'),patch.object(p.c,'prerequisite_gate',return_value={'mock':'explicit fake'}),
              patch.object(Path,'mkdir',side_effect=AssertionError('coordinator is read only'))):
            result=p.prepare(PLAN,DIGEST)
        self.assertFalse(result['creates_outputs']);self.assertFalse(result['ready_for_execution'])

    def test_clone_commands_are_local_independent_and_pinned(self):
        dest=c.RUNS/'synthetic001/con-agua';cmds=c.clone_commands('conagua',c.origins()['conagua'],dest)
        self.assertIn('--no-local',cmds[0]);self.assertIn('--no-hardlinks',cmds[0]);self.assertIn('--no-checkout',cmds[0])
        self.assertEqual(cmds[1][-2:],['--detach',c.profile('conagua')['commit']])
        self.assertEqual(cmds[2][-1],c.profile('conagua')['origin'])
        env=c.git_environment(c.RUNS/'synthetic001/control')
        self.assertEqual(env['GIT_ALLOW_PROTOCOL'],'file');self.assertEqual(env['GIT_CONFIG_VALUE_2'],'')

    def test_independent_git_rejects_alternates_symlink_hardlink(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory)/'project';root.mkdir();git=root/'.git';(git/'objects/info').mkdir(parents=True)
            (git/'config').write_text('[core]\n')
            self.assertFalse(c.independent_git(root)['alternates'])
            alternate=git/'objects/info/alternates';alternate.write_text('/old/objects')
            with self.assertRaises(ValueError):c.independent_git(root)
            alternate.unlink();(git/'bad').symlink_to('/old/objects')
            with self.assertRaises(ValueError):c.independent_git(root)
            (git/'bad').unlink();os.link(git/'config',git/'linked')
            with self.assertRaises(ValueError):c.independent_git(root)

    def test_shallow_history_recorded_honestly_not_shared(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'.git').mkdir();(root/'.git/shallow').write_text('a'*40+'\n')
            self.assertTrue(c.independent_git(root)['shallow_history'])

    def test_new_library_expansion_preserves_real_default_declaration(self):
        config={'defaultTargets':copy.deepcopy(c.profile('conleche')['targets']),'testDriver':'ConLecheTests',
                'lean_lib':[{'name':'ConLecheTests','srcDir':'tests','globs':['ConLecheTests.*']}]}
        original=copy.deepcopy(config)
        roots=c.helper_roots('conleche',config,{'tests/ConLecheTests.lean':'x','tests/ConLecheTests/One.lean':'y'})
        self.assertEqual(set(roots['module_sources']),{'ConLecheTests','ConLecheTests.One'});self.assertEqual(config,original)
        with self.assertRaises(ValueError):c.helper_roots('conleche',{**config,'defaultTargets':['ConLecheTests']},{})

    def test_actual_small_configs_and_inventory_root_resolution(self):
        import tomllib
        for name in ('conleche','conagua'):
            config=tomllib.loads((c.origins()[name]/'lakefile.toml').read_text())
            roots=c.helper_roots(name,config,c.source_inventory(name))
            if name=='conagua':
                self.assertEqual(roots['module_sources']['ConRon.Dump.Pins'],'vendor/con-ron/ConRon/Dump/Pins.lean')
                self.assertEqual(roots['binaries'],['bin/e2e-diff','bin/e2e-l','bin/e2e-ref','bin/romgen'])
            else:self.assertEqual(roots['module_sources'],{'ConLecheTests':'tests/ConLecheTests.lean'})
            self.assertFalse(roots['dependency_closure_audited'])

    def test_resources_positive_and_forged_headline(self):
        values=resources();self.assertEqual(a.resource_gate(*values)['samples'],1)
        values=resources();values[2][0]['memory']['effective_headroom_bytes']+=1
        with self.assertRaises(ValueError):a.resource_gate(*values)

    def test_resources_oom_reset_elapsed_group_and_policy_fail(self):
        for kind in ('oom','elapsed','duplicate','group','policy','empty','peakbool'):
            receipt,admission,samples,final=resources()
            if kind=='oom':samples[0]['memory']['cgroups'][0]['events']['oom']=1
            elif kind=='elapsed':samples[0]['elapsed_seconds']=0.3
            elif kind=='duplicate':samples[0]['members']*=2
            elif kind=='group':samples[0]['members'][0]['pgrp']=99
            elif kind=='policy':receipt['policy']['timeout_seconds']=9999
            elif kind=='empty':admission['cgroups']=[]
            else:receipt['sampled_peak_group_rss_bytes']=False
            with self.subTest(kind=kind),self.assertRaises(ValueError):a.resource_gate(receipt,admission,samples,final)

    def test_process_identity_primitives_and_leader_consistency(self):
        for kind in ('parentbool','startbool','leadergroup','memberstart','selfparent','state'):
            values=resources();receipt,admission,samples,final=values
            # Copy leader: fixture otherwise aliases the constant identity.
            receipt['leader']=copy.deepcopy(OWN)
            if kind=='parentbool':receipt['leader']['ppid']=True
            elif kind=='startbool':samples[0]['members'][0]['start_ticks']=True
            elif kind=='leadergroup':receipt['leader']['pgrp']=99
            elif kind=='memberstart':samples[0]['members'][0]['start_ticks']=201
            elif kind=='selfparent':samples[0]['members'][0]['ppid']=20
            else:samples[0]['members'][0]['state']='not-a-state'
            with self.subTest(kind=kind),self.assertRaises(ValueError):a.resource_gate(*values)

    def test_complete_runner_requires_primitive_zero_and_no_stop(self):
        receipt={'schema':1,'status':'command_passed_not_proof_accepted','exit_code':0,'failure':None,
                 'finished_utc':'2026-12-04T00:00:00+00:00','proof_acceptance':False,'full_port_complete':False,
                 'runner_sha256':c.FROZEN['linux_job.py']}
        a.completed_runner_gate(receipt)
        for change in ({'exit_code':False},{'stop_action':{}},{'emergency_stop':{}},{'cleanup_failure':None}):
            with self.subTest(change=change),self.assertRaises(ValueError):a.completed_runner_gate({**receipt,**change})

    def test_bound_parser_consumes_only_verified_buffer(self):
        with patch.object(a.c.r,'read_verified',return_value=b'{"verified":true}') as verified:
            with patch.object(Path,'read_bytes',side_effect=AssertionError('second unbound read forbidden')):
                self.assertEqual(a.read_bound(Path('/unused/record'),'a'*64),{'verified':True})
        self.assertEqual(verified.call_count,1)

    def test_log_original_descriptor_required(self):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'log'
            with path.open('x+b') as stream:
                stream.write(b'clone complete\n');stream.flush();self.assertEqual(w.captured_log(stream,path)['bytes'],15)
                path.rename(Path(directory)/'original');path.write_bytes(b'clone complete\n')
                with self.assertRaises(ValueError):w.captured_log(stream,path)

    def test_fake_git_completion_rejects_any_leftover_zombie(self):
        process=Mock(pid=30);process.wait.return_value=0
        with tempfile.TemporaryDirectory() as directory:
            control=Path(directory)
            table={10:PARENT,20:OWN,30:{**CHILD,'state':'Z'},40:{'pid':40,'ppid':10,'pgrp':20,'state':'Z','start_ticks':400}}
            with (patch.object(w.subprocess,'Popen',return_value=process),patch.object(w.os,'waitid',return_value=Mock()),
                  patch.object(c.r,'process_info',return_value=CHILD),patch.object(c.r,'processes',return_value=table)):
                with self.assertRaisesRegex(ValueError,'unexpected live OR zombie'):w.execute(['/synthetic/git'],control,0,PARENT,OWN)
            process.wait.assert_not_called()

    def test_fake_git_completion_has_no_new_session(self):
        process=Mock(pid=30);process.wait.return_value=0
        with tempfile.TemporaryDirectory() as directory:
            control=Path(directory)
            with (patch.object(w.subprocess,'Popen',return_value=process) as spawn,patch.object(w.os,'waitid',return_value=Mock()),
                  patch.object(c.r,'process_info',return_value=CHILD),patch.object(c.r,'processes',side_effect=[{10:PARENT,20:OWN,30:{**CHILD,'state':'Z'}},{10:PARENT,20:OWN}])):
                result=w.execute(['/synthetic/git'],control,0,PARENT,OWN)
            self.assertFalse(spawn.call_args.kwargs['start_new_session']);self.assertEqual(result['return_code'],0)
            a.command_gate(result,['/synthetic/git'],0,control,10,OWN)
            for change in ('not-zombie','pidbool','extra'):
                altered=copy.deepcopy(result)
                if change=='not-zombie':altered['before_reap'][1]['state']='R'
                elif change=='pidbool':altered['child']['pid']=True
                else:altered['after_reap'].append(copy.deepcopy(OWN))
                with self.subTest(change=change),self.assertRaises(ValueError):a.command_gate(altered,['/synthetic/git'],0,control,10,OWN)

if __name__=='__main__':unittest.main()
