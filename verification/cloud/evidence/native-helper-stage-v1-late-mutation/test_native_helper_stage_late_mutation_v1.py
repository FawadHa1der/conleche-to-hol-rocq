#!/usr/bin/env python3
"""Frozen-v1 full-audit counterexamples using ONLY synthetic temporary files.

These tests demonstrate unwanted acceptance, not a successful real staging job.
Real processes, locks, proc reads, default audits and tool scans are blocked.
"""
import sys
sys.dont_write_bytecode=True
import contextlib
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

CLOUD=Path(__file__).parent
def load(filename,name):
    spec=importlib.util.spec_from_file_location(name,CLOUD/filename)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
v1=load('review_native_helper_stage_v1.py','late_mutation_v1_auditor')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()

def write(path,value):
    Path(path).write_text(json.dumps(value,sort_keys=True)+'\n')

def signature(path):
    st=Path(path).stat();return [st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns]

class SyntheticAudit:
    """Real auditor control flow and real local hash/inventory reads.

    Only provenance/runtime leaves are faked: plan validation, system tool
    identity, selected distribution scan, source-Git and actual default replay.
    No filesystem outside this temporary fixture is mutated.
    """
    def __init__(self,module,base):
        self.a=module;self.c=module.c;self.base=Path(base);self.hits=0
        self.run=self.base/'run';self.control=self.run/'control';self.control.mkdir(parents=True)
        self.evidence=self.base/'evidence';self.attempt=self.evidence/('20261204T000000-'+'a'*32);self.attempt.mkdir(parents=True)
        self.receipt_path=self.attempt/'receipt.json';self.plan_path=self.base/'plan.json'
        self.self_path=self.base/'auditor.py';self.self_path.write_bytes(Path(module.__file__).read_bytes())
        self.self_sha=sha(self.self_path)
        self.python=self.base/'python';self.python.write_bytes(b'synthetic executable identity; never executed')
        self.projects=self.c.projects(self.run)
        for name,project in self.projects.items():
            (project/'.git').mkdir(parents=True);(project/'.git/config').write_text('synthetic independent Git config\n')
            (project/'Source.lean').write_text('synthetic source '+name+'\n')
            (project/'lakefile.toml').write_text('name = "synthetic"\n')
            if name!='Kraken':(project/'_tmp').mkdir()
        for name in ('home','tmp','config'):(self.control/name).mkdir()
        self.origins={name:self.base/'accepted'/name for name in self.projects}
        self.prerequisites={'synthetic_default_audits':'actual leaf explicitly mocked'}
        self.tools={'synthetic_selected_tool_scan':'explicitly mocked'}
        self.origin_results={name:{'synthetic_unchanged_origin':name} for name in self.projects}
        self.roots={name:{'synthetic_helper_roots':name} for name in ('conleche','conagua')}
        self.plan={'run':str(self.run),'evidence':str(self.evidence),
                   'controls':{'python':{'path':str(self.python),'sha256':sha(self.python)}}}
        write(self.plan_path,self.plan);self.plan_sha=sha(self.plan_path)
        self.input_map={str(self.plan_path):self.plan_sha,str(self.self_path):self.self_sha,str(self.python):sha(self.python)}
        self.own={'pid':20,'ppid':10,'pgrp':20,'state':'S','start_ticks':200,'rss_bytes':1024}
        self.expected={'command':self.c.worker_argv(self.plan,self.plan_path,self.plan_sha),'cwd':str(self.c.ROOT),
                       'inputs':self.input_map,'expected_outputs':self.c.outputs(self.plan),
                       'policy':self.c.stage_policy(),'executable':self.plan['controls']['python'],
                       'runner_sha256':self.c.FROZEN['linux_job.py']}
        self.request={'schema':1,'status':'not_started','exit_code':None,'failure':None,
                      'proof_acceptance':False,'full_port_complete':False,**self.expected}
        write(self.attempt/'request.json',self.request)
        self.memory={'host_total_bytes':64*1024**3,'host_available_bytes':32*1024**3,
                     'effective_headroom_bytes':24*1024**3,'cgroups':[{'path':'/sys/fs/cgroup','usage_bytes':8*1024**3,
                     'limits_bytes':{'memory.max':32*1024**3,'memory.high':None},
                     'events':{'oom':0,'oom_kill':0,'oom_group_kill':0}}]}
        for name in ('admission.json','final-memory.json'):write(self.attempt/name,self.memory)
        write(self.attempt/'samples.jsonl',{'elapsed_seconds':0.5,'memory':self.memory,'members':[self.own]})
        (self.attempt/'command.log').write_text('synthetic outer log\n')
        initial={'schema':'native_helper_source_stage_record_v1','status':'staging','started_utc':'2026-12-04T00:00:00+00:00',
                 'plan':str(self.plan_path),'plan_sha256':self.plan_sha,'inputs':self.input_map,
                 'parent_contract':{'runner_pid':10,'runner_start_ticks':100,'worker_pid':20,'worker_start_ticks':200,
                    'lock_key':[8,1,123],'request_path':str(self.attempt/'request.json'),'request_sha256':sha(self.attempt/'request.json')},
                 'prerequisites_before':self.prerequisites,'origins_before':self.origin_results,'tool_before':self.tools,
                 'commands':[],'initial_project_artifact_reuse_count':0,'acquisition':'synthetic local clone; never executed',
                 'helper_builds_started':False,'proof_acceptance':False,'full_port_complete':False}
        write(self.control/'started.json',initial)
        record=copy.deepcopy(initial);record.update(status='source_staged_not_built',started_sha256=sha(self.control/'started.json'),
                tool_after=self.tools,prerequisites_after=self.prerequisites,origins_after=self.origin_results)
        commands=[command for name,dest in self.projects.items() for command in self.c.clone_commands(name,self.origins[name],dest)]
        for index,command in enumerate(commands):
            log=self.control/('command-%02d.log'%index);log.write_text('synthetic Git acquisition log\n')
            child={'pid':100+index,'ppid':20,'pgrp':20,'state':'S','start_ticks':300+index}
            record['commands'].append({'argv':command,'cwd':str(self.c.ROOT),'environment':self.c.git_environment(self.control),
                'return_code':0,'elapsed_seconds':0.01,'log':str(log),'log_identity':{'sha256':sha(log),'bytes':log.stat().st_size,'stat':signature(log)},
                'child':child,'before_reap':[self.own,{**child,'state':'Z'}],'after_reap':[self.own],'unexpected_descendants':False})
        self.source_snapshot=self.source_state(self.run,True)
        sources={'schema':'native_helper_fresh_sources_v1','sources':self.source_snapshot,
                 'git_files':{name:self.c.core.file_inventory(project/'.git') for name,project in self.projects.items()},
                 'helper_roots':self.roots,'build_artifacts':{},'project_artifacts_inherited':0}
        write(self.control/'sources.json',sources);record['sources_sha256']=sha(self.control/'sources.json')
        write(self.control/'stage.json',record)
        self.receipt={'schema':1,'status':'command_passed_not_proof_accepted','exit_code':0,'failure':None,
                      'finished_utc':'2026-12-04T00:00:01+00:00','proof_acceptance':False,'full_port_complete':False,
                      'elapsed_seconds':1.0,'leader':self.own,'sampled_peak_group_rss_bytes':1024,
                      'minimum_headroom_bytes':24*1024**3,**self.expected,
                      'outputs':{path:sha(path) for path in self.expected['expected_outputs']},
                      'evidence_files':{p.name:sha(p) for p in self.attempt.iterdir()}}
        write(self.receipt_path,self.receipt);self.receipt_sha=sha(self.receipt_path)

    def source_state(self,run,fresh):
        return {name:{'files':self.c.core.file_inventory(project,('.git','.lake','_tmp'))} for name,project in self.projects.items()}

    def mutate(self,kind):
        self.hits+=1
        targets={'source':self.projects['conleche']/'Source.lean','git':self.projects['conagua']/'.git/config',
                 'log':self.control/'command-00.log','raw':self.attempt/'samples.jsonl',
                 'started':self.control/'started.json','stage':self.control/'stage.json',
                 'sources':self.control/'sources.json','auditor':self.self_path}
        if kind=='extra-control':(self.control/'unexpected').write_text('late extra\n')
        elif kind=='extra-build':(self.projects['conleche']/'.lake/build').mkdir(parents=True)
        elif kind=='extra-cache':(self.projects['conagua']/'_tmp/cache').mkdir()
        elif kind=='same-byte-source':
            path=targets['source'];raw=path.read_bytes();path.unlink();path.write_bytes(raw)
        elif kind=='same-byte-dir':
            directory=self.control/'home';directory.rename(self.base/'old-home');directory.mkdir()
        elif kind=='evidence-extra':(self.attempt/'unexpected').write_text('late raw extra\n')
        else:
            with targets[kind].open('ab') as stream:stream.write(b'\n')

    def invoke(self,hook=None,kind=None):
        original_verified=self.c.r.verified_file
        def trigger(where):
            if hook==where and self.hits==0:self.mutate(kind)
        def prerequisites(plan):trigger('prerequisite');return self.prerequisites
        def origin(project,*args):
            trigger('origin')
            return self.origin_results[next(name for name,path in self.origins.items() if path==project)]
        def verified(path,digest):
            result=original_verified(path,digest)
            if Path(path)==self.receipt_path:trigger('final-receipt')
            return result
        blocked=lambda *args,**kwargs:(_ for _ in ()).throw(AssertionError('real process/audit/lock/tool scan blocked'))
        with contextlib.ExitStack() as stack:
            for target in ('subprocess.Popen','subprocess.run','subprocess.check_output','os.fork','os.kill','os.killpg',
                           'os.waitid','os.waitpid','os.pidfd_open','fcntl.flock'):
                stack.enter_context(patch(target,side_effect=blocked))
            for obj,name in ((self.c.core,'git'),(self.c.core,'verify_distribution'),(self.c.defaults,'reaudit'),
                             (self.c.r,'processes'),(self.c.r,'process_info')):
                stack.enter_context(patch.object(obj,name,side_effect=blocked))
            replacements=[(self.a,'__file__',str(self.self_path)),(self.c,'read_plan',lambda *args:(self.plan,self.plan_path)),
                (self.c,'inputs',lambda *args:dict(self.input_map)),(self.c,'verify_git_tools',lambda *args:None),
                (self.c,'source_state',self.source_state),(self.c,'source_inventory',lambda *args:{}),
                (self.c,'helper_roots',lambda name,*args:self.roots[name]),(self.c,'tool_state',lambda:self.tools),
                (self.c,'prerequisite_gate',prerequisites),(self.c,'origins',lambda:self.origins),
                (self.c.core,'verify_source',origin),(self.c.r,'verified_file',verified)]
            for obj,name,value in replacements:stack.enter_context(patch.object(obj,name,value))
            arguments=[self.plan_path,self.plan_sha,self.receipt_path,self.receipt_sha]
            if self.a is not v1:arguments.append(self.self_sha)
            return self.a.audit(*arguments)

class FrozenV1Counterexamples(unittest.TestCase):
    def test_control_full_audit_accepts_only_synthetic_fixture(self):
        with tempfile.TemporaryDirectory() as directory:
            fixture=SyntheticAudit(v1,directory);self.assertTrue(fixture.invoke()['source_staging_authenticated'])

    def test_late_persistent_mutations_wrongly_accepted_by_frozen_v1(self):
        for hook in ('prerequisite','origin','final-receipt'):
            for kind in ('source','git','log','raw','started','extra-control','extra-build','extra-cache','same-byte-source','same-byte-dir','evidence-extra'):
                with self.subTest(hook=hook,kind=kind),tempfile.TemporaryDirectory() as directory:
                    fixture=SyntheticAudit(v1,directory);result=fixture.invoke(hook,kind)
                    self.assertEqual(fixture.hits,1);self.assertTrue(result['source_staging_authenticated'])

    def test_last_receipt_hook_returns_new_unvalidated_digests(self):
        for kind,key,path in [('auditor','auditor_sha256','auditor'),('stage','stage_sha256','stage'),('sources','sources_sha256','sources')]:
            with self.subTest(kind=kind),tempfile.TemporaryDirectory() as directory:
                fixture=SyntheticAudit(v1,directory)
                target=fixture.self_path if path=='auditor' else fixture.control/(path+'.json')
                before=sha(target);result=fixture.invoke('final-receipt',kind)
                self.assertNotEqual(before,sha(target));self.assertEqual(result[key],sha(target))
                self.assertTrue(result['source_staging_authenticated'])

if __name__=='__main__':unittest.main()
