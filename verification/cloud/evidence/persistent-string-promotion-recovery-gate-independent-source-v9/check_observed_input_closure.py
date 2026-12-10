"""Independent fixed-source predicate fixtures; no actual boundary inputs."""
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import tempfile

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
OUT=E/'persistent-string-promotion-recovery-gate-independent-source-v9'
SOURCE=E/'persistent-string-promotion-recovery-gate-source-v9/observed_input_closure.py'
SOURCE_SHA='912b12de6cd7595fb7b3c96dadee84cb2991206c6abceb1e3b986e59732ae9d9'
SNAPSHOT=C/'hol_remaining100_snapshot_v2.py'
SNAPSHOT_SHA='33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa'
def require(v,m):
    if not v:raise ValueError(m)
source=SOURCE.read_bytes();assert hashlib.sha256(source).hexdigest()==SOURCE_SHA
with (OUT/'draft01-observed_input_closure.py').open('xb')as f:f.write(source)
ns={'Path':Path,'require':require,'__name__':'_source_only_fixture'}
exec(compile(source,str(SOURCE),'exec',dont_inherit=True,optimize=0),ns)
predicate=ns['v9_validate_observed_input_closure']
ALIAS=ns['V9_PYTHON_ALIAS'];CANON=ns['V9_PYTHON_CANONICAL'];SHA=ns['V9_PYTHON_SHA']
assert ALIAS=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
assert CANON=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
assert SHA=='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
GATE=ROOT/'verification/cloud/evidence/fictional-gate.json';ORDINARY=str(ROOT/'fictional-input.json');OTHER=str(ROOT/'fictional-target.json')
rows=[]
class SymbolicSnapshot:
    def __init__(self,files,targets=None,lexical=None):
        self.files=copy.deepcopy(files);self.targets=targets or {};self.lexical=lexical or {};self.bind_calls=[]
    def bind(self,p):
        self.bind_calls.append(p)
        return Path(self.lexical.get(p,p)),Path(self.targets.get(p,p))
def case(name,files,pins,accepted,targets=None,lexical=None):
    snapshot=SymbolicSnapshot(files,targets,lexical);before=copy.deepcopy(snapshot.files);before_pins=copy.deepcopy(pins);error=None
    try:predicate(snapshot,GATE,pins)
    except ValueError as exc:error=str(exc)
    assert (error is None)==accepted,(name,error)
    assert snapshot.files==before and pins==before_pins,name+' mutated observations or pins'
    rows.append({'name':name,'expected_accept':accepted,'observed_accept':error is None,'error':error,'observations_and_input_map_unchanged':True})
case('ordinary canonical observation',{ORDINARY:'a'*64},{ORDINARY:'a'*64},True)
case('fixed alias with canonical observation and pin',{ALIAS:SHA,CANON:SHA},{CANON:SHA},True,{ALIAS:CANON})
case('fixed alias reverse observation order',{CANON:SHA,ALIAS:SHA},{CANON:SHA},True,{ALIAS:CANON})
case('gate-file exception preserved',{str(GATE):'b'*64},{ORDINARY:'a'*64},True)
case('complete mixed symbolic observation set',{str(GATE):'b'*64,ORDINARY:'a'*64,ALIAS:SHA,CANON:SHA},{ORDINARY:'a'*64,CANON:SHA},True,{ALIAS:CANON})
case('snapshot files must be dict',[],{CANON:SHA},False)
case('input refs must be dict',{CANON:SHA},[],False)
case('observed path must be primitive string',{7:SHA},{CANON:SHA},False)
case('observed path absolute',{'relative':SHA},{'relative':SHA},False)
case('observed dot spelling canonical',{'/workspace/./fixture':SHA},{'/workspace/./fixture':SHA},False)
case('observed parent component refused',{'/workspace/a/../fixture':SHA},{'/workspace/a/../fixture':SHA},False)
case('ordinary missing input pin',{ORDINARY:'a'*64},{OTHER:'a'*64},False)
case('ordinary different input hash',{ORDINARY:'a'*64},{ORDINARY:'b'*64},False)
case('ordinary changed lexical binding',{ORDINARY:'a'*64},{ORDINARY:'a'*64},False,lexical={ORDINARY:OTHER})
case('unknown alias refused even with lexical pin',{ORDINARY:'a'*64},{ORDINARY:'a'*64,OTHER:'a'*64},False,{ORDINARY:OTHER})
case('unknown Python-like alias cannot normalize',{ALIAS+'x':SHA,CANON:SHA},{ALIAS+'x':SHA,CANON:SHA},False,{ALIAS+'x':CANON})
case('fixed alias different resolved target',{ALIAS:SHA,CANON:SHA},{CANON:SHA},False,{ALIAS:OTHER})
case('fixed alias unchanged lexical target is insufficient',{ALIAS:SHA,CANON:SHA},{CANON:SHA},False)
case('fixed alias different lexical binding',{ALIAS:SHA,CANON:SHA},{CANON:SHA},False,{ALIAS:CANON},{ALIAS:CANON})
case('fixed alias missing canonical observation',{ALIAS:SHA},{CANON:SHA},False,{ALIAS:CANON})
case('fixed alias wrong canonical observation',{ALIAS:SHA,CANON:'0'*64},{CANON:SHA},False,{ALIAS:CANON})
case('fixed alias missing canonical input pin',{ALIAS:SHA,CANON:SHA},{ORDINARY:SHA},False,{ALIAS:CANON})
case('fixed alias wrong canonical input pin',{ALIAS:SHA,CANON:SHA},{CANON:'0'*64},False,{ALIAS:CANON})
case('fixed alias cannot be added to input map',{ALIAS:SHA,CANON:SHA},{ALIAS:SHA,CANON:SHA},False,{ALIAS:CANON})
for index,bad in enumerate(['0'*64,None,True,1,[],{}]):
    case('fixed alias wrong observed digest type/value '+str(index),{ALIAS:bad,CANON:SHA},{CANON:SHA},False,{ALIAS:CANON})
for index,bad in enumerate([None,True,1,[],{}]):
    case('fixed alias wrong canonical observation type/value '+str(index),{ALIAS:SHA,CANON:bad},{CANON:SHA},False,{ALIAS:CANON})
for index,bad in enumerate([None,True,1,[],{}]):
    case('fixed alias wrong canonical pin type/value '+str(index),{ALIAS:SHA,CANON:SHA},{CANON:bad},False,{ALIAS:CANON})

# Real Snapshot semantics are checked separately on temporary fictional paths.
# Fixed production Python names/hashes above are never opened or substituted.
snapshot_source=SNAPSHOT.read_bytes();assert hashlib.sha256(snapshot_source).hexdigest()==SNAPSHOT_SHA
snap_ns={'__name__':'_real_snapshot_fictional_fixture','__file__':str(SNAPSHOT)}
exec(compile(snapshot_source,str(SNAPSHOT),'exec',dont_inherit=True,optimize=0),snap_ns)
for mode in ('stable','retarget_same_bytes','replace_target_same_bytes','replace_alias_with_regular_file'):
    with tempfile.TemporaryDirectory(prefix='v9-snapshot-fictional-',dir='/tmp')as d:
        directory=Path(d);target=directory/'target';alias=directory/'alias';replacement=directory/'replacement';payload=b'fictional identity fixture\n';target.write_bytes(payload);replacement.write_bytes(payload);alias.symlink_to(target.name)
        sha=hashlib.sha256(payload).hexdigest();s=snap_ns['Snapshot']();s.file(target,sha);s.file(alias,sha)
        assert s.files=={str(target):sha,str(alias):sha}
        if mode=='retarget_same_bytes':alias.unlink();alias.symlink_to(replacement.name)
        elif mode=='replace_target_same_bytes':os.replace(replacement,target)
        elif mode=='replace_alias_with_regular_file':alias.unlink();alias.write_bytes(payload)
        error=None
        try:s.finish()
        except ValueError as exc:error=str(exc)
        assert (error is None)==(mode=='stable'),(mode,error)
        rows.append({'name':'real Snapshot '+mode,'expected_accept':mode=='stable','observed_accept':error is None,'error':error,'fictional_files_only':True})

record={'schema':'persistent_string_promotion_v9_shared_closure_independent_fixture_results_v1','source':{'path':str(SOURCE),'sha256':SOURCE_SHA},'snapshot_source':{'path':str(SNAPSHOT),'sha256':SNAPSHOT_SHA},'case_count':len(rows),'passed_count':len(rows),'cases':rows,'fixed_production_constants_preserved':True,'symbolic_Snapshot_cases_are_not_actual_physical_observations':True,'real_Snapshot_cases_use_only_temporary_fictional_files':True,'actual_alias_or_Python_read':False,'actual_guard_outer_prepare_gate_or_scan_executed':False,'frozen_sources_modified':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p=OUT/'shared-closure-fixture-results-v1.json'
with p.open('xb')as f:f.write(raw)
print(json.dumps({'results':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'passed_count':len(rows),'actual_alias_or_Python_read':False,'full_port_complete':False},sort_keys=True))
