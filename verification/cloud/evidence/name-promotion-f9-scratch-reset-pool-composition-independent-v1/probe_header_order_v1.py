"""Pure witness of checked-fixture header order versus literal scratchVacB."""
from pathlib import Path
import ast
import builtins
import contextlib
import hashlib
import io
import json
import os
import socket
import subprocess
import sys
from unittest.mock import patch

R=Path('/workspace/conleche-to-hol-rocq')
C='verification/cloud/'
A=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-source-v1/'
D=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-independent-v1/'
pins={}
def read(path,sha):
    p=R/path;assert p.resolve()==p and path.startswith(('rocq/',C))
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==sha
    pins[path]={'path':path,'bytes':len(b),'sha256':sha};return b
input_raw=read(A+'input-pins.json','d47d031975002f497276573faa8de47a8f139dc4c77604e070f54d93ce7d52a7')
inputs=json.loads(input_raw)['files']
code_path='rocq/AguaLArenaScratchResetCode.v'
code=read(code_path,inputs[code_path]['sha256']).decode()
vac=code.split('Definition scratchVacB sa :=',1)[1].split('Fixpoint scratchVacS',1)[0]
assert vac.index('Ld64T sa (Var 0) (Const (W 1))')<vac.index('Ld64T sa (Var 0) (Const (W 0))')
fixture=read(A+'pure_fixtures.py','81be4877b570ec9bc3e6ce3ff69e11f3ce6814b3ca6ff9e498bd83d5e30f5b89')
run=next(n for n in ast.parse(fixture).body if isinstance(n,ast.FunctionDef)and n.name=='run_checks')
body=[n for n in run.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in {'BoundsFailure','checked_reset'}]
assert len(body)==2
old=C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/test_pure_models.py'
guard=read(old,'e7abe5cf57e12bf8158a598af1562ff5a4537037894aba0a5e7ed88e0cea4a2d')
guards=[n for n in ast.parse(guard).body if isinstance(n,ast.FunctionDef)and n.name in {'deny','audit','pure'}]
assert len(guards)==3
ns={'contextlib':contextlib,'patch':patch,'builtins':builtins,'io':io,'os':os,'socket':socket,
    'subprocess':subprocess,'DENIED':[],'active':False,'MOD':1<<64,'LIMIT':1<<62,'EPOCH':1<<32,'POOL':1<<40,
    'SLOTS':(3,5,7,9,11,13,15,17,19,21,23,26,28,30,32,34,36,38,40),
    'COUNTS':(3,5,7,9,11,13,15,17,19,21,23,27,29,31,33,35,37,39,41)}
exec(compile(ast.Module(body=guards+body,type_ignores=[]),'selected source-only checked-fixture helpers','exec'),ns)
sys.addaudithook(ns['audit'])
witnesses=[]
with ns['pure']():
    for header in [(),(0,),(0,0)+(91,)*16]:
        ctl=[0]*63;ctl[62]=1<<62
        memory={(1,False):tuple(ctl),(62,False):(0,)}
        for a in ns['SLOTS']:memory[(a,True)]=(0,0)+(91,)*16
        memory[(3,True)]=header
        result,events,error=ns['checked_reset'](memory)
        observed=[e for e in events if e[0]=='read'and e[1]==(3,True)]
        literal_events=[];literal_failure=None
        for index in [1,0]:
            literal_events.append(('read',(3,True),index))
            if index>=len(header):literal_failure=literal_events[-1];break
        assert observed!=literal_events
        witnesses.append({'header_length':len(header),'V1_fixture_read_events':observed,
            'literal_header_read_events':literal_events,'V1_fixture_failure':error,
            'literal_first_header_failure':literal_failure,'order_mismatch':True,
            'first_failure_mismatch':error!=literal_failure if literal_failure is not None else False})
    assert witnesses[0]['V1_fixture_failure']==('read',(3,True),0)
    assert witnesses[0]['literal_first_header_failure']==('read',(3,True),1)
    assert ns['DENIED']==[]
for path,row in pins.items():read(path,row['sha256'])
result={'schema':'f9_pool_composition_independent_header_order_witness_v1',
    'candidate_source_review_passed':False,'finding':'Checked-list fixture reads header0 before header1; literal scratchVacB reads header1 before header0.',
    'witnesses':witnesses,'inputs':list(pins.values()),'Rocq_source_statement_defect_found':False,
    'required_narrow_correction':'Swap cursor/count checked loads and correct the empty-header failure to index1; retain all V1 bytes and add ordering regressions.',
    'guarded_operation_attempts':ns['DENIED'],'source_only':True,'actual_compiler_kernel_or_interpreter_run':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(R/(D+'header-order-witness-v1.json')).open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'witnesses':len(witnesses),'all_order_mismatches_confirmed':True,
    'empty_header_first_failure_mismatch':True,'source_only':True,'full_port_complete':False}))
