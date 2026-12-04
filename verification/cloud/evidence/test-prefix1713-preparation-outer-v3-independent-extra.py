#!/usr/bin/env python3
"""Additional pure independent probes; no actual launcher or guard import."""
import ast, copy, datetime, hashlib, io, json, math, os, re, stat, sys, traceback, types
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT=C/'evidence/prefix1713-preparation-outer-independent-v3'
# Reuse the independent access blockers, not its executable audit/replay body.
review=C/'evidence/review-prefix1713-preparation-outer-v3-independent.py'
audit_node=next(n for n in ast.parse(review.read_text()).body if isinstance(n,ast.FunctionDef)and n.name=='audit')
blocked=[]
exec(compile(ast.Module(body=[audit_node],type_ignores=[]),'<independent-blocker>','exec'))
sys.addaudithook(audit)
source=C/'evidence/test-prefix1713-preparation-outer-v3.py'
text=source.read_text()
limit=text.index("good('recorded-HOL42729-success-terminal'")
fixture={'__file__':str(source),'__name__':'independent_fixture_setup'}
exec(compile(text[:limit],str(source)+'#fixture-setup','exec'),fixture)
ns=fixture['ns'];fake=fixture['fictional'];check=fixture['check'];BASE=fixture['BASE'];GATE=fixture['GATE']
ref=fixture['ref'];stamp=fixture['stamp'];FLAGS=fixture['FLAGS'];cases=[]
def accepted(label,fn):
    fn();cases.append({'case':label,'accepted':True})
def rejected(label,fn):
    try:fn()
    except (ValueError,KeyError,TypeError,RuntimeError):cases.append({'case':label,'rejected':True});return
    raise AssertionError('invalid fixture accepted: '+label)
def later(recorded=True,code=0):
    data=fake(True,0);gate=data[str(GATE)];job=copy.deepcopy(gate['intervening_jobs'][0])
    job.update(session_id=50000,launcher_pid=900010,exit_code=code,collection=ref(BASE/'later-collection.json'),
        outcome=ref(BASE/'later-outcome.json'),receipt_refs=[ref(BASE/'later-receipt.json')]if recorded else[],
        unrecorded_child_group_identity=not recorded,root_precommand_refusal=None if recorded else ref(BASE/'later-diagnosis.json'))
    outcome={**data[str(BASE/'outcome.json')],'started_utc':stamp(7),'finished_utc':stamp(11),'outer_exit_code':code}
    collection=copy.deepcopy(data[str(BASE/'collection.json')]);collection.update(session_id=50000,arguments={'session_id':50000},recorded_utc=stamp(12))
    collection['tool_result'].update(exit_code=code,output=json.dumps(outcome))
    receipt=copy.deepcopy(data[str(BASE/'receipt.json')]);receipt.update(started_utc=stamp(8),finished_utc=stamp(10),exit_code=code,
        status='command_passed_not_proof_accepted'if code==0 else'command_failed',command=['SYNTHETIC-LATER-COMMAND'])
    receipt['leader'].update(pid=900001,pgrp=900001,start_ticks=999)
    diagnosis=copy.deepcopy(data[str(BASE/'diagnosis.json')]);diagnosis.update(session_id=50000,launcher_pid=900010,
        collection=job['collection'],outcome=job['outcome'],recorded_utc=stamp(13))
    for name,value in [('later-outcome.json',outcome),('later-collection.json',collection),('later-receipt.json',receipt),('later-diagnosis.json',diagnosis)]:data[str(BASE/name)]=value
    gate['intervening_jobs'].append(job);gate['issued_utc']=stamp(16)
    absence=data[str(BASE/'absence.json')];absence.update(started_utc=stamp(14),finished_utc=stamp(15))
    if recorded:absence['leaders'].append(receipt['leader'])
    absence['groups']=sorted(row['pgrp']for row in absence['leaders'])
    return data
accepted('later-success-receipt-and-exact-group-union',lambda:check(later()))
accepted('later-failed-receipt-and-exact-group-union',lambda:check(later(True,1)))
accepted('other-later-root-diagnosed-zero-command-refusal',lambda:check(later(False,1)))
data=later();data[str(BASE/'absence.json')]['leaders'].pop();data[str(BASE/'absence.json')]['groups'].pop()
rejected('later-receipt-group-missing-from-absence',lambda:check(data))
data=later();data[str(BASE/'absence.json')].update(started_utc=stamp(8),finished_utc=stamp(9))
rejected('absence-after-HOL-but-before-latest-job',lambda:check(data))
data=later(False,1);data[str(BASE/'later-diagnosis.json')]['recorded_utc']=stamp(17)
rejected('absence-predates-latest-root-diagnosis',lambda:check(data))
data=later(False,1);data[str(GATE)]['intervening_jobs'][-1]['root_precommand_refusal']=None
rejected('later-zero-receipts-without-root-diagnosis',lambda:check(data))
data=later();data[str(BASE/'later-receipt.json')]['exit_code']=None
rejected('latest-receipt-still-running',lambda:check(data))
data=later();data[str(BASE/'later-collection.json')]['tool_result']['exit_code']=None
rejected('latest-session-not-collected',lambda:check(data))
data=later();data[str(BASE/'later-collection.json')]['tool_result']['output']+='\n{}'
rejected('later-collection-extra-output-object',lambda:check(data))
data=later();data[str(BASE/'absence.json')]['observations']=[fixture['rawrow'](900010)]
rejected('later-launcher-present-even-without-group-member',lambda:check(data))
data=later();data[str(BASE/'absence.json')]['observations']=[fixture['rawrow'](800001,900001)]
rejected('later-group-member-present',lambda:check(data))
data=later();data[str(GATE)]['intervening_jobs'][0]['receipt_refs'][0]=ref(BASE/'later-receipt.json')
rejected('eight-length-vector-substitutes-known-first-receipt',lambda:check(data))
data=later();data[str(GATE)]['intervening_jobs'][-1]['all_command_receipts_listed']=False
rejected('latest-job-declines-complete-receipt-attestation',lambda:check(data))
data=later();data[str(GATE)]['intervening_jobs'].reverse()
rejected('intervening-jobs-reversed-chronology',lambda:check(data))
for text in ['{"x":1,"x":2}','{"x":{"y":1,"y":2}}','{"x":NaN}','{"x":Infinity}','{"x":1e999}']:
    rejected('strict-json-'+text,lambda text=text:ns['strict_json_loads'](text))
accepted('strict-json-finite-nested',lambda:ns['require'](ns['same_json'](ns['strict_json_loads']('{"x":[1,2.5]}'),{'x':[1,2.5]}),'exact finite JSON'))
for a,b in [(True,1),(1,1.0),({'x':False},{'x':0}),([1],[True])]:
    accepted('exact-json-distinguishes-'+repr((a,b)),lambda a=a,b=b:ns['require'](not ns['same_json'](a,b),'JSON coercion'))

# Execute only the helper-loader function with fake paths/hash/module/compile.
loader=next(n for n in ast.parse((C/'evidence/launch-prefix1713-preparation-actual-v3.py').read_text()).body if isinstance(n,ast.FunctionDef)and n.name=='load_runtime_helpers')
def helper_case(kind=None):
    calls=[];compiled=[];reads=[];pins=ns['HELPER_PINS']
    class FakePath:
        def __init__(self,value):self.value=str(value)
        def __str__(self):return self.value
        def __truediv__(self,name):return FakePath(self.value+'/'+name)
        @property
        def stem(self):return Path(self.value).stem
        def read_bytes(self):reads.append(self.value);return ('CHECKED '+self.value).encode()
    class FakeHash:
        def __init__(self,data):self.name=Path(data.decode().removeprefix('CHECKED ')).name
        def hexdigest(self):return '0'*64 if kind=='changed-helper'else pins[self.name]
    def compiled_fake(content,path,mode,**kwargs):
        assert content==('CHECKED '+path).encode() and mode=='exec' and kwargs=={'dont_inherit':True,'optimize':0}
        compiled.append(content);return content
    def exec_fake(code,scope):
        assert code is compiled[-1];calls.append(code);scope['Snapshot']='SYNTHETIC-SNAPSHOT'
    local=dict(ns);local.update(CLOUD=FakePath(C),runtime_guard=lambda:None,
        hashlib=types.SimpleNamespace(sha256=FakeHash),types=types,compile=compiled_fake,exec=exec_fake,
        _EXACT_BUFFER_GUARD={'helper_sha256':{str(C/name):('0'*64 if kind=='guard-mismatch'else sha)for name,sha in pins.items()}})
    exec(compile(ast.Module(body=[loader],type_ignores=[]),'<fake-helper-loader>','exec'),local)
    try:local['load_runtime_helpers']()
    except ValueError:
        assert not calls and not compiled;raise
    assert kind is None and len(calls)==len(reads)==2 and local['Snapshot']=='SYNTHETIC-SNAPSHOT'
accepted('runtime-helpers-execute-exact-checked-buffers',helper_case)
rejected('runtime-helper-byte-change-before-compile',lambda:helper_case('changed-helper'))
rejected('runtime-helper-external-pin-disagrees',lambda:helper_case('guard-mismatch'))
assert not blocked
record={'schema':'prefix1713_preparation_outer_independent_extra_pure_v3','cases':cases,
    'positive':sum(row.get('accepted',False)for row in cases),'negative':sum(row.get('rejected',False)for row in cases),
    'file_process_and_lock_audit_hook_active':True,'blocked_attempts':blocked,
    'fixture_snapshot_bypasses_digests_explicitly':True,'actual_launcher_or_guard_import_or_execution':False,
    'actual_execution':False,'actual_preparation':False,'kernel_executed':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
with(OUT/'extra-pure-result.json').open('x')as stream:json.dump(record,stream,sort_keys=True,indent=2);stream.write('\n')
print(json.dumps({k:record[k]for k in ['positive','negative','blocked_attempts']}))
