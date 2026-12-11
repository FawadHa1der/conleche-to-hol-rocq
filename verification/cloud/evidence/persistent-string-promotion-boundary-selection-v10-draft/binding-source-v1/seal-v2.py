"""Additive freeze of exact held binder02 source and counterexample tests."""
import hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/binding-source-v1');files={}
def add(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h
 assert len(b)<=32*2**20;assert str(p)not in files or files[str(p)]==d;files[str(p)]=d;return b
old=json.loads(add(H/'manifest.json','91adb1dd394881021464d58e86f767616e582526265bc42d8fc727bbbe96a399'))
for p,h in old['files'].items():add(p,h)
add(H/'freeze.json','7859f732f66a0a2705e7c257700c54830ab612d995fff7072d0cb68ef1ca359d')
for name in ('seal-tool-return.json','commit-allowlist.txt','build.draft02.py','test_build_v2.py','source-checks-v2.json','tests-v2-tool-return.json','correction-v2.json','SELECTED-v2.md','seal-v2.py'):add(H/name)
assert files[str(H/'build.draft02.py')]=='0f5c407a4c312bb797f82dda7c1b4bd2790abaf0199d24da3a8c5558713f7a58'
old_source=(H/'build.py').read_text();new_source=(H/'build.draft02.py').read_text()
added=" need(type(obs['blocking_findings'])is list and obs['blocking_findings']==[],'root source observation has no blocking findings')\n"
assert new_source.count(added)==1
assert new_source.replace(added,'').replace("docs['driver_root_source_review'],obs):","docs['driver_root_source_review']):")==old_source
report=json.loads((H/'source-checks-v2.json').read_bytes());assert report['check_count']==286 and report['candidate_binding_bytes_saved']is report['actual_root_observation_used']is False
selected={'path':str(H/'build.draft02.py'),'sha256':files[str(H/'build.draft02.py')]}
manifest={'schema':'promotion_v13_held_binding_source_manifest_v1','files':dict(sorted(files.items())),'file_count':len(files),'source':selected,'author_check_count':286,'exact_two_precondition_changes_verified':True,'actual_binding_or_history_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def write(p,value):
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
m=write(H/'manifest-v2.json',manifest)
f=write(H/'freeze-v2.json',{'schema':'promotion_v13_held_binding_source_freeze_v1','manifest':m,'source':selected,'actual_binding_or_history_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'file_count':len(files),'full_port_complete':False},sort_keys=True))
