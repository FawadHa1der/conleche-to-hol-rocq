"""Freeze pure held binding source; no proposed binding or history is written."""
import hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/binding-source-v1');files={}
def add(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h
 assert len(b)<=32*2**20;assert str(p)not in files or files[str(p)]==d;files[str(p)]=d;return b
source=add(H/'build.py','17851ed1537b321355c46613b0cebf4664dcb7792ed68116a4877cda695b060f')
ns={'__name__':'_held_source_seal','__file__':str(H/'build.py')};exec(compile(source,str(H/'build.py'),'exec'),ns)
for r in ns['FIXED'].values():add(r['path'],r['sha256'])
C=Path(ns['C'])
for name in ('persistent-string-promotion-recovery-root-source-review-v13.json','persistent-string-promotion-recovery-independent-source-review-v13.json','persistent-string-promotion-boundary-builder-root-source-review-v8.json','persistent-string-promotion-boundary-builder-independent-source-review-v8.json'):add(C/name)
add(C/'evidence/persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
add(Path(ns['DRIVER']['path']),ns['DRIVER']['sha256'])
for name in ('test_build.py','source-checks.json','tests-tool-return.json','CONTRACT.md','PARAMETERS.pending.json','seal.py'):add(H/name)
report=json.loads((H/'source-checks.json').read_bytes());assert report['check_count']==279 and report['candidate_binding_bytes_saved']is report['actual_root_observation_used']is False
manifest={'schema':'promotion_v13_held_binding_source_manifest_v1','files':dict(sorted(files.items())),'file_count':len(files),'source':{'path':str(H/'build.py'),'sha256':files[str(H/'build.py')]},'author_check_count':279,'actual_binding_or_history_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def write(p,value):
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
m=write(H/'manifest.json',manifest)
f=write(H/'freeze.json',{'schema':'promotion_v13_held_binding_source_freeze_v1','manifest':m,'source':manifest['source'],'actual_binding_or_history_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'file_count':len(files),'full_port_complete':False},sort_keys=True))
