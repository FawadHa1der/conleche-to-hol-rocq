#!/usr/bin/env python3
"""Pure fictional gate/flow fixtures; no runtime helpers or actual launcher import."""
import ast
import copy
import datetime
import hashlib
import io
import json
from pathlib import Path
import re
from types import SimpleNamespace
import traceback

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE=C/'evidence/launch-prefix1713-preparation-actual-v3.py'
OUT=C/'evidence/prefix1713-preparation-outer-v3-bound42729-pure-tests'
tree=ast.parse(SOURCE.read_text())
definitions=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
constants=[n for n in tree.body if isinstance(n,ast.Assign)]
ns={'__file__':str(SOURCE),'Path':Path,'re':re,'json':json,'datetime':datetime,'hashlib':hashlib,
    'traceback':traceback,'math':__import__('math')}
exec(compile(ast.Module(body=constants+definitions,type_ignores=[]),str(SOURCE)+'#definitions-only','exec'),ns)
PLAN=ns['PLAN'];plan=json.loads(PLAN.read_text());cases=[]

class FakeSnapshot:
    def __init__(self,data):self.data=copy.deepcopy(data);self.files={};self.events=[]
    def file(self,path,digest=None):self.files[str(path)]=digest;self.events.append('file');return digest
    def json(self,path,digest=None):self.file(path,digest);return copy.deepcopy(self.data[str(path)])
    def bind(self,path):self.events.append('bind');return Path(path),Path(path)
    def finish(self):self.events.append('finish');return {'synthetic':True}

def ref(path):return {'path':str(path),'sha256':'a'*64}
def good(label,fn):
    fn();cases.append({'case':label,'accepted':True})
def bad(label,fn):
    try:fn()
    except (ValueError,KeyError,TypeError,RuntimeError,AssertionError):cases.append({'case':label,'rejected':True});return
    raise AssertionError('mutation accepted: '+label)

# Exact existing repository boundary metadata only, copied into a fake snapshot.
boundary_data={}
for name,row in plan['scheduling_predecessor']['controls'].items():
    path=Path(row['path']);assert path.is_relative_to(C.parent.parent)
    data=path.read_bytes();assert hashlib.sha256(data).hexdigest()==row['sha256']
    if name.endswith('.json'):boundary_data[str(path)]=json.loads(data)
baseline=ns['known_boundary'](FakeSnapshot(boundary_data),plan)
good('pinned2664_124leaders_189raw',lambda:ns['known_boundary'](FakeSnapshot(boundary_data),plan))

def mutate_path(obj,path,value):
    current=obj
    for key in path[:-1]:current=current[key]
    current[path[-1]]=value
def boundary_bad(name,label,path,value):
    data=copy.deepcopy(boundary_data);target=plan['scheduling_predecessor']['controls'][name]['path']
    mutate_path(data[target],path,value)
    bad(label,lambda:ns['known_boundary'](FakeSnapshot(data),plan))
for name,path,value in [
    ('outer-session-collection.json',['session_id'],True),
    ('outer-session-collection.json',['tool_result','exit_code'],None),
    ('outer-session-collection.json',['tool_result','output'],'{}'),
    ('outer-session-collection.json',['tool'],'exec_command'),
    ('outer-session-collection.json',['tool_result','chunk_id'],''),
    ('outer-session-collection.json',['tool_result','wall_time_seconds'],float('nan')),
    ('root-terminal-observation.json',['whole_generation_preservation_verified'],False),
    ('root-terminal-observation.json',['usable_as_origin'],True),
    ('raw-preservation-attempt/request.json',['status'],'finished'),
    ('raw-preservation-attempt/request.json',['policy','reserve_bytes'],0),
    ('raw-preservation-attempt/receipt.json',['runner_sha256'],'0'*64),
    ('post-terminal-group-absence.json',['launcher_pid_absent'],False),
    ('post-terminal-group-absence.json',['errors'],['incomplete']),
    ('post-terminal-group-absence.json',['disappeared'],[1]),
    ('post-terminal-group-absence.json',['members'],[1]),
    ('post-terminal-group-absence.json',['observations'],[]),
    ('post-terminal-group-absence.json',['observations',0,'raw_stat'],'bad'),
    ('post-terminal-group-absence.json',['groups'],[]),
    ('post-terminal-group-absence.json',['leaders'],[]),
]:boundary_bad(name,'baseline-'+name+'-'+str(path),path,value)

BASE=C/'evidence/SYNTHETIC-ONLY-prefix-preparation-fixture'
GATE=BASE/'root-gate.json'
LAUNCHER={'path':str(SOURCE),'sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest()}
ns['_EXACT_BUFFER_GUARD']={'launcher':LAUNCHER}
canonical=ns['canonical_gate_path']
ns['canonical_gate_path']=lambda snapshot,path:Path(path)
FLAGS={'proof_acceptance':False,'full_port_complete':False}
def stamp(second):return '2030-01-01T00:00:%02d+00:00'%second
def rawrow(pid=800001,pgrp=800001):
    fields=['R']+['0']*49;fields[1]='1';fields[2]=str(pgrp);fields[3]=str(pgrp);fields[19]='1234'
    raw=f'{pid} (synthetic process) '+' '.join(fields)+'\n'
    return {'pid':pid,'pgrp':pgrp,'start_ticks':1234,'state':'R','raw_stat':raw}
def fictional(recorded=True,exit_code=0):
    data={};session=42729;launcher_pid=700010
    outcome={'schema':'synthetic_outcome','started_utc':stamp(1),'finished_utc':stamp(5),'outer_exit_code':exit_code,**FLAGS}
    collection={'schema':'synthetic_collection','session_id':session,'tool':'write_stdin','arguments':{'session_id':session},
        'tool_result':{'exit_code':exit_code,'chunk_id':'synthetic-exact-terminal','wall_time_seconds':0.01,'output':json.dumps(outcome)},'recorded_utc':stamp(6),**FLAGS}
    job={'session_id':session,'collection':ref(BASE/'collection.json'),'outcome':ref(BASE/'outcome.json'),
        'collection_schema':'synthetic_collection','outcome_schema':'synthetic_outcome','exit_code':exit_code,
        'receipt_refs':[ref(BASE/'receipt.json')]if recorded else [],'unrecorded_child_group_identity':not recorded,
        'launcher_pid':launcher_pid,'all_command_receipts_listed':True,'root_precommand_refusal':None if recorded else ref(BASE/'diagnosis.json')}
    leader={'pid':700001,'pgrp':700001,'ppid':700000,'start_ticks':777,'rss_bytes':0,'state':'R'}
    receipt={'schema':1,'runner_sha256':ns['RUNNER_SHA'],'scope':'command execution evidence only',
        'exit_code':exit_code,'status':'command_passed_not_proof_accepted'if exit_code==0 else'command_failed',
        'started_utc':stamp(2),'finished_utc':stamp(4),'leader':leader,'command':['SYNTHETIC-ONLY-COMMAND'],**FLAGS}
    diagnosis={'schema':'prefix1713_root_precommand_refusal_v1','issuer':'root','session_id':session,
        'collection':job['collection'],'outcome':job['outcome'],'launcher_pid':launcher_pid,'actual_command_count':0,
        'zero_actual_commands':True,'unrecorded_child_group_identity':True,'all_command_receipts_listed':True,
        'reason':'SYNTHETIC ONLY: root diagnosed refusal before any guarded command','recorded_utc':stamp(7),**FLAGS}
    leaders=baseline['leaders']+([leader]if recorded else[])
    absence={'schema':'prefix1713_preparation_root_one_shot_absence_v3','leaders':leaders,
        'groups':sorted(row['pgrp']for row in leaders),'observations':[rawrow()],
        'members':[],'errors':[],'disappeared':[],'started_utc':stamp(8),'finished_utc':stamp(9),**FLAGS}
    gate={'schema':'prefix1713_preparation_root_one_shot_gate_v3','issuer':'root','one_shot':True,
        'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'issued_utc':stamp(10),
        'recipe':{'path':str(PLAN),'sha256':ns['PLAN_SHA']},'launcher':LAUNCHER,
        'outer_source_clearance':ref(BASE/'clearance.json'),'command_argv':plan['command_argv'],'resource_policy':plan['outer_policy'],
        'destinations':{'build':str(ns['BUILD']),'evidence':str(ns['EVIDENCE']),'log':str(ns['LOG']),'outer_evidence':str(ns['OUT'])},
        'baseline_absence':plan['scheduling_predecessor']['controls']['post-terminal-group-absence.json'],
        'intervening_jobs':[job],'fresh_root_absence':ref(BASE/'absence.json'),**FLAGS}
    clearance={'schema':'prefix1713_preparation_outer_root_source_review_v3','source_review_passed':True,
        'blocking_findings':[],'launcher':LAUNCHER,'recipe':gate['recipe'],'actual_execution_authorized':False,**FLAGS}
    for name,value in [('root-gate.json',gate),('clearance.json',clearance),('collection.json',collection),
                       ('outcome.json',outcome),('receipt.json',receipt),('diagnosis.json',diagnosis),('absence.json',absence)]:data[str(BASE/name)]=copy.deepcopy(value)
    if recorded:
        # Eight independent fictional command receipts represent the minimum
        # already confirmed by root; the final root gate must enumerate all.
        for index in range(1,8):
            name='receipt-%d.json'%index
            extra=copy.deepcopy(receipt);extra['leader']['pid']+=index;extra['leader']['pgrp']+=index;extra['leader']['start_ticks']+=index
            data[str(BASE/name)]=extra
            data[str(GATE)]['intervening_jobs'][0]['receipt_refs'].append(ref(BASE/name))
            data[str(BASE/'absence.json')]['leaders'].append(extra['leader'])
        data[str(BASE/'absence.json')]['groups']=sorted(row['pgrp']for row in data[str(BASE/'absence.json')]['leaders'])
    known = {'schema':'hol_remaining100_root_recorded_command_lower_bound_v1','session_id':42729,
        'actual_recorded_commands_at_least':8,'partial_observation_not_terminal_collection_or_complete_receipt_list':True,
        'precommand_zero_receipt_description_incompatible_with_observed_history':True,'command_receipts':[],**FLAGS}
    for index in range(8):
        name='receipt.json'if index==0 else'receipt-%d.json'%index
        value=data.get(str(BASE/name),receipt)
        known['command_receipts'].append({**ref(BASE/name),**{key:copy.deepcopy(value[key])for key in ['command','leader','started_utc','finished_utc']}})
    data[str(C/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json')]=known
    return data
def check(data):return ns['root_scheduling_gate'](FakeSnapshot(data),plan,str(GATE),'a'*64,baseline)
good('recorded-HOL42729-success-terminal',lambda:check(fictional(True,0)))
good('recorded-HOL42729-failed-terminal',lambda:check(fictional(True,1)))
bad('root-diagnosis-cannot-replace-eight-confirmed-HOL42729-commands',lambda:check(fictional(False,1)))
def diagnosis_check(data):
    job=data[str(GATE)]['intervening_jobs'][0]
    return ns['root_precommand_refusal'](FakeSnapshot(data),job,data[str(BASE/'collection.json')],data[str(BASE/'outcome.json')])
good('root-diagnosed-precommand-refusal-helper-other-unknown-job',lambda:diagnosis_check(fictional(False,1)))
data=fictional(True,0);data[str(GATE)]['intervening_jobs'][0]['receipt_refs'].pop()
bad('HOL42729-fewer-than-eight-confirmed-receipts',lambda:check(data))
knownpath=str(C/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json')
for key,value in [('schema','other'),('session_id',1),('actual_recorded_commands_at_least',7),
    ('partial_observation_not_terminal_collection_or_complete_receipt_list',False),
    ('precommand_zero_receipt_description_incompatible_with_observed_history',False),('proof_acceptance',True)]:
    data=fictional(True,0);data[knownpath][key]=value
    bad('known-HOL-lower-bound-'+key,lambda data=data:check(data))
for field in ['path','sha256']:
    data=fictional(True,0);data[str(GATE)]['intervening_jobs'][0]['receipt_refs'][0][field]='substituted'
    bad('known-HOL-receipt-ref-substitution-'+field,lambda data=data:check(data))
for key,value in [('command',['WRONG']),('leader',{'pid':700001,'pgrp':700001,'ppid':700000,'start_ticks':778,'rss_bytes':0,'state':'R'}),
    ('started_utc',stamp(3)),('finished_utc',stamp(3))]:
    data=fictional(True,0);data[str(BASE/'receipt.json')][key]=value
    bad('known-HOL-receipt-metadata-'+key,lambda data=data:check(data))

data=fictional(True,1);data[str(BASE/'receipt.json')]['status']='resource_stopped'
good('recorded-resource-stop-terminal',lambda:check(data))
def mutation(file,path,value,zero=False):
    data=fictional(not zero,1 if zero else 0);mutate_path(data[str(BASE/file)],path,value)
    return lambda:diagnosis_check(data) if zero else check(data)
for file,path,value in [
    ('root-gate.json',['schema'],'other'),('root-gate.json',['issuer'],'child'),
    ('root-gate.json',['one_shot'],False),('root-gate.json',['serial_slot_assigned'],False),
    ('root-gate.json',['all_intervening_jobs_listed'],False),('root-gate.json',['recipe','sha256'],'0'*64),
    ('root-gate.json',['launcher','sha256'],'0'*64),('root-gate.json',['command_argv'],[]),
    ('root-gate.json',['resource_policy','rss_cap_bytes'],0),('root-gate.json',['destinations','build'],'/not-used'),
    ('root-gate.json',['baseline_absence','sha256'],'0'*64),('root-gate.json',['intervening_jobs'],[]),
    ('root-gate.json',['issued_utc'],stamp(2)),('root-gate.json',['proof_acceptance'],True),
    ('clearance.json',['source_review_passed'],False),('clearance.json',['blocking_findings'],['blocker']),
    ('clearance.json',['launcher','sha256'],'0'*64),('clearance.json',['actual_execution_authorized'],True),
    ('clearance.json',['schema'],'recipe-review-only'),
    ('root-gate.json',['intervening_jobs',0,'all_command_receipts_listed'],False),
    ('root-gate.json',['intervening_jobs',0,'session_id'],True),
    ('root-gate.json',['intervening_jobs',0,'exit_code'],None),
    ('root-gate.json',['intervening_jobs',0,'receipt_refs'],[]),
    ('root-gate.json',['intervening_jobs',0,'unrecorded_child_group_identity'],True),
    ('root-gate.json',['intervening_jobs',0,'launcher_pid'],True),
    ('collection.json',['tool'],'exec_command'),('collection.json',['session_id'],1),
    ('collection.json',['arguments','session_id'],True),('collection.json',['tool_result','exit_code'],None),
    ('collection.json',['tool_result','output'],'{}'),('collection.json',['tool_result','chunk_id'],''),
    ('collection.json',['tool_result','wall_time_seconds'],float('inf')),
    ('collection.json',['recorded_utc'],stamp(0)),('collection.json',['full_port_complete'],True),
    ('receipt.json',['schema'],True),('receipt.json',['exit_code'],None),('receipt.json',['runner_sha256'],'0'*64),
    ('receipt.json',['scope'],'proof accepted'),('receipt.json',['status'],'running'),
    ('receipt.json',['exit_code'],1),('receipt.json',['finished_utc'],stamp(9)),
    ('receipt.json',['leader','pgrp'],700002),('receipt.json',['leader','start_ticks'],True),
    ('receipt.json',['proof_acceptance'],True),
    ('absence.json',['schema'],'older'),('absence.json',['leaders'],[]),('absence.json',['groups'],[]),
    ('absence.json',['observations'],[]),('absence.json',['observations',0,'raw_stat'],'bad'),
    ('absence.json',['observations',0,'pgrp'],800002),('absence.json',['errors'],['bad']),
    ('absence.json',['disappeared'],[42]),('absence.json',['members'],[42]),
    ('absence.json',['started_utc'],stamp(0)),('absence.json',['finished_utc'],stamp(20)),
    ('absence.json',['proof_acceptance'],True),
]:bad('gate-'+file+'-'+str(path),mutation(file,path,value))
for path,value in [(['issuer'],'child'),(['schema'],'other'),(['session_id'],1),(['launcher_pid'],True),
    (['actual_command_count'],False),(['actual_command_count'],1),(['zero_actual_commands'],False),
    (['unrecorded_child_group_identity'],False),(['all_command_receipts_listed'],False),(['reason'],''),
    (['collection','sha256'],'0'*64),(['outcome','sha256'],'0'*64),(['recorded_utc'],stamp(0)),
    (['proof_acceptance'],True),(['full_port_complete'],True)]:bad('zero-command-diagnosis-'+str(path),mutation('diagnosis.json',path,value,True))
bad('zero-command-success-not-refusal',lambda:check(fictional(False,0)))
data=fictional(True,0);data[str(GATE)]['intervening_jobs']*=2
bad('duplicate-later-session',lambda:check(data))
data=fictional(True,0);data[str(GATE)]['intervening_jobs'][0]['receipt_refs']*=2
bad('duplicate-later-receipt',lambda:check(data))
data=fictional(True,0);data[str(BASE/'absence.json')]['observations']*=2
bad('duplicate-raw-observation',lambda:check(data))
data=fictional(True,0);data[str(BASE/'absence.json')]['observations']=[rawrow(700010)]
bad('prior-launcher-present',lambda:check(data))
data=fictional(True,0);data[str(BASE/'absence.json')]['observations']=[rawrow(800001,700001)]
bad('prior-group-member-present',lambda:check(data))
data=fictional(True,0);data[str(GATE)]['extra']=True
bad('extra-gate-field',lambda:check(data))

# Real canonical gate predicate, against fake path metadata only.
class FakePath:
    aliases=set();bad_type=set();bad_links=set();out_alias=False
    def __init__(self,value):self.value=str(value);self.real=Path(value)
    def __str__(self):return self.value
    def __truediv__(self,v):return FakePath(self.real/v)
    def __eq__(self,o):return str(self)==str(o)
    def __hash__(self):return hash(self.value)
    def is_absolute(self):return self.real.is_absolute()
    def is_relative_to(self,p):return self.real.is_relative_to(Path(str(p)))
    @property
    def parts(self):return self.real.parts
    @property
    def parents(self):return [FakePath(p) for p in self.real.parents]
    def resolve(self,strict=True):return FakePath('/alias')if self.value in self.aliases else self
    def is_symlink(self):return self.value in self.aliases
    def lstat(self):
        leaf=self.value==str(GATE)
        return SimpleNamespace(st_mode=(0o020000 if self.value in self.bad_type else 0o100600 if leaf else 0o040700),st_nlink=2 if self.value in self.bad_links else 1)
class CanonSnapshot:
    def bind(self,p):return p,FakePath('/alias')if FakePath.out_alias else p
oldpath,oldcloud,oldstat=ns['Path'],ns['CLOUD'],ns.get('stat')
ns['Path']=FakePath;ns['CLOUD']=FakePath(C);ns['stat']=__import__('stat')
good('canonical-root-gate-fake-path',lambda:canonical(CanonSnapshot(),str(GATE)))
for path in ['relative','/tmp/gate.json',str(C/'evidence'),str(C/'evidence')+'/x/../gate.json',str(GATE).replace('/root-gate','//root-gate')]:
    bad('canonical-path-'+path,lambda path=path:canonical(CanonSnapshot(),path))
for field,value in [('aliases',{str(GATE)}),('aliases',{str(GATE.parent)}),('bad_type',{str(GATE)}),('bad_type',{str(GATE.parent)}),('bad_links',{str(GATE)}),('out_alias',True)]:
    setattr(FakePath,field,value);bad('canonical-'+field+'-'+str(value),lambda:canonical(CanonSnapshot(),str(GATE)));setattr(FakePath,field,False if field=='out_alias'else set())
ns['Path']=oldpath;ns['CLOUD']=oldcloud;ns['stat']=oldstat

# Preflight callbacks are entirely mocked: no current paths, memory or /proc.
class LexicalPath(type(Path())):
    def resolve(self,strict=False):return self
base_ns=dict(ns)
def flow(kind):
    local=dict(base_ns);events=[]
    data={str(PLAN):plan,str(local['ROOT_RECIPE_REVIEW']):json.loads(local['ROOT_RECIPE_REVIEW'].read_text())}
    snapshot=FakeSnapshot(data)
    def finish():events.append('finish');return {'synthetic':True}
    snapshot.finish=finish
    local['Path']=LexicalPath
    local['runtime_guard']=lambda:events.append('guard')
    local['sys']=SimpleNamespace(executable=plan['python']['path'])
    local['os']=SimpleNamespace(environ={})
    local['known_boundary']=lambda *_:baseline
    gate={'leaders':baseline['leaders'],'required_absent_pids':baseline['required_absent_pids']}
    local['root_scheduling_gate']=lambda *_:gate
    local['canonical_fresh_parent']=lambda *_:events.append('fresh')
    local['linux_job']=SimpleNamespace(DEFAULT_LOCK=Path(plan['shared_lock']),memory_sample=lambda:{'effective_headroom_bytes':(8 if kind=='low_memory'else 9)*2**30})
    local['shutil']=SimpleNamespace(disk_usage=lambda _ :SimpleNamespace(free=(3 if kind=='low_disk'else 4)*2**30))
    def scan(_):
        events.append('scan');assert events[-2]=='finish'
        if kind=='scan_refusal':raise local['GroupScanRefusal']({'synthetic_rejected':True})
        return {'observations':[{'pid':baseline['required_absent_pids'][0]if kind=='launcher_present'else 800001}], 'errors':[]}
    local['scan_groups']=scan
    function=next(n for n in definitions if isinstance(n,ast.FunctionDef)and n.name=='preflight')
    exec(compile(ast.Module(body=[function],type_ignores=[]),'<mocked-preflight>','exec'),local)
    try:
        value=local['preflight'](snapshot,str(GATE),'a'*64)
    except (ValueError,RuntimeError):
        if kind=='pass':raise
        assert 'scan'not in events if kind in ('low_memory','low_disk')else events[-1]=='scan'
        return
    assert kind=='pass'
    assert value[0]['command_argv']==plan['command_argv'] and events[-2:]==['finish','scan']
    assert value[2]['complete_independent_preparation_audit_required_before_execute']is True
for kind in ['pass','low_memory','low_disk','scan_refusal','launcher_present']:good('mocked-preflight-'+kind,lambda kind=kind:flow(kind))

assert not OUT.exists()
OUT.mkdir()
record={'schema':'prefix1713_preparation_outer_v3_pure_tests_v1','cases':cases,
    'positive':sum(row.get('accepted',False)for row in cases),'negative':sum(row.get('rejected',False)for row in cases),
    'launcher_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'harness_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'actual_launcher_import_or_execution':False,'actual_process_resource_prefix_build_archive_or_lock_read':False,
    'synthetic_snapshot_bypasses_digests_explicitly':True,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
with(OUT/'result.json').open('x')as stream:json.dump(record,stream,sort_keys=True,indent=2);stream.write('\n')
print(json.dumps({k:record[k]for k in ['positive','negative','launcher_sha256']}))
