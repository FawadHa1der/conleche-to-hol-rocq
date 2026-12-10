"""Test the real V3 consumer on authenticated synthetic metadata, without file access helpers."""
import ast
import copy
import datetime
import hashlib
import json
import pathlib

ROOT=pathlib.Path(__file__).resolve().parents[4]
CLOUD=ROOT/'verification/cloud'
OUT=pathlib.Path(__file__).resolve().parent
source=CLOUD/'evidence/guard-hol-remaining100-completed-audit-v3.py'
raw=source.read_bytes();digest=hashlib.sha256(raw).hexdigest()
assert digest=='78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'
def same(a,b):
    if type(a)is not type(b):return False
    if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
    if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
    return a==b
def reference(snapshot,ref):
    assert type(ref)is dict and set(ref)=={'path','sha256'}
    value=snapshot[ref['path']]
    assert hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest()==ref['sha256']
    return value
names={'require','integer','exact','timestamp','false_flags','leader','verify_receipt','verify_later_jobs'}
nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names]
assert {n.name for n in nodes}==names
namespace={'datetime':datetime,'reference':reference,'RUNNER_SHA':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'V3-pure-later-job-consumer','exec'),namespace)
def timestamp(n):return '2040-01-01T00:00:%02d+00:00'%n
def fixture():
    outcome={'schema':'synthetic_preservation_outer_outcome','started_utc':timestamp(10),'finished_utc':timestamp(20),
             'outer_exit_code':0,'proof_acceptance':False,'full_port_complete':False,
             'runner_combined_output':{'encoding':'base64','data':'','byte_count':0,'sha256':hashlib.sha256(b'').hexdigest()}}
    collection={'tool':'write_stdin','session_id':50000,'arguments':{'session_id':50000},'recorded_utc':timestamp(30),
                'tool_result':{'exit_code':0,'chunk_id':'synthetic-chunk','wall_time_seconds':0.1,'output':json.dumps(outcome)},
                'proof_acceptance':False,'full_port_complete':False}
    start={'launcher_pid':60000,'recorded_utc':timestamp(10),'proof_acceptance':False,'full_port_complete':False}
    receipt={'schema':1,'runner_sha256':namespace['RUNNER_SHA'],'scope':'command execution evidence only',
             'exit_code':0,'status':'command_passed_not_proof_accepted','failure':None,
             'started_utc':timestamp(11),'finished_utc':timestamp(19),'proof_acceptance':False,'full_port_complete':False,
             'leader':{'pid':60002,'pgrp':60002,'ppid':60001,'start_ticks':10000,'rss_bytes':1000,'state':'R'}}
    values={'outcome':outcome,'collection':collection,'launch_start':start,'receipt':receipt}
    return values
def verify(values,job_mutation=lambda x:None):
    snapshot={};refs={}
    for name,value in values.items():
        p='/synthetic-only/'+name+'.json';snapshot[p]=value
        refs[name]={'path':p,'sha256':hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest()}
    job={'session_id':50000,'collection':refs['collection'],'outcome':refs['outcome'],'launch_start':refs['launch_start'],
         'receipt_refs':[refs['receipt']],'all_command_receipts_listed':True,'unrecorded_child_group_identity':False}
    job_mutation(job)
    leaders=[];pids=[]
    result=namespace['verify_later_jobs'](snapshot,[job],namespace['timestamp'](timestamp(0)),leaders,pids,same,json.loads)
    assert len(leaders)==1 and pids==[60000]
    return result
checks=[]
def positive(name,change=lambda x:None):
    values=fixture();change(values);verify(values);checks.append({'name':name,'expected':'pass','passed':True})
def negative(name,change=lambda x:None,job=lambda x:None):
    values=fixture();change(values)
    try:verify(values,job)
    except (ValueError,RuntimeError,KeyError,TypeError,AssertionError):
        checks.append({'name':name,'expected':'refusal','passed':True});return
    raise AssertionError('accepted invalid case '+name)
positive('single_collected_JSON_envelope_and_complete_receipt')
def failed(values):
    values['outcome']['outer_exit_code']=1
    values['collection']['tool_result'].update(exit_code=1,output=json.dumps(values['outcome']))
    values['receipt'].update(exit_code=1,status='command_failed',failure='synthetic failure')
positive('collected_failed_command_remains_failed',failed)
negative('raw_linux_job_summary_not_outcome',lambda v:v['collection']['tool_result'].update(output='{"status":"command_passed_not_proof_accepted"}'))
negative('stdout_prefix_not_JSON',lambda v:v['collection']['tool_result'].update(output='runner output\n'+json.dumps(v['outcome'])))
negative('wrong_tool_session',lambda v:v['collection']['arguments'].update(session_id=50001))
negative('lost42729_cannot_be_ordinary',job=lambda j:j.update(session_id=42729))
negative('zero_receipt_job_unsupported',job=lambda j:j.update(receipt_refs=[]))
negative('unrecorded_child_rejected',job=lambda j:j.update(unrecorded_child_group_identity=True))
negative('incomplete_receipt_listing',job=lambda j:j.update(all_command_receipts_listed=False))
negative('missing_launcher_PID',lambda v:v['launch_start'].pop('launcher_pid'))
negative('outcome_not_collected_exactly',lambda v:v['outcome'].update(outer_exit_code=1))
negative('receipt_outside_interval',lambda v:v['receipt'].update(finished_utc=timestamp(21)))
negative('collection_before_completion',lambda v:v['collection'].update(recorded_utc=timestamp(19)))
negative('proof_acceptance_not_allowed',lambda v:v['receipt'].update(proof_acceptance=True))
negative('full_port_not_allowed',lambda v:v['outcome'].update(full_port_complete=True))
negative('wrong_runner',lambda v:v['receipt'].update(runner_sha256='0'*64))
assert source.read_bytes()==raw
report={'schema':'preservation_outer_independent_later_job_contract_tests_v1','status':'pure_consumer_compatibility_checked',
 'consumer_source':str(source),'consumer_sha256':digest,'AST_selected_functions':sorted(names),
 'positives':2,'refusals':14,'checks':checks,
 'reference_is_authenticated_synthetic_metadata_stub':True,'filesystem_identity_helper_executed':False,
 'source_outer_not_yet_bound_by_this_consumer_fixture':True,'actual_job_or_original_artifact_access':False,
 'proof_acceptance':False,'full_port_complete':False}
with (OUT/'later-job-contract-test-results.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'status':report['status'],'positives':2,'refusals':14,'actual_job_or_original_artifact_access':False}))
