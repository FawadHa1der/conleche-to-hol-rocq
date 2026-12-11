"""Freeze finite source packet only; no runtime consumer or payload observation."""
import hashlib,json
from pathlib import Path
D=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft')
H=D/'selection-resolution-source-v1';files={}
def add(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h
 assert len(b)<=32*2**20;assert str(p)not in files or files[str(p)]==d;files[str(p)]=d;return b
template=json.loads(add(D/'configuration.pending.json','7b56cdd71f7bca1eaf3a38c0d42bacf1ee6aae9249f89eb227c17b9863e2b772'))
for r in template['known_source_anchors'].values():add(r['path'],r['sha256'])
source=add(H/'resolve.draft02.py','473950cada9ab0b21a1c3892c6be402180a7a84294b5f823aa03c7d2367466ce')
ns={'__name__':'_held_source_seal','__file__':str(H/'resolve.draft02.py')};exec(compile(source,str(H/'resolve.draft02.py'),'exec'),ns)
for r in ns['FIXED'].values():add(r['path'],r['sha256'])
add(D/'role-static-contract-v1/contract-v2.json','f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e')
for name in ('resolve.py','resolve.draft02.py','correction-v2.json','test_resolve.py','source-checks.json','tests-tool-return.json','CONTRACT.md','seal.py'):add(H/name)
report=json.loads((H/'source-checks.json').read_bytes());assert report['check_count']==78 and report['actual_production_declaration_or_census_performed']is False
assert sum(Path(p).stat().st_size for p in files)<=128*2**20
manifest={'schema':'promotion_v13_selection_resolution_source_manifest_v1','files':dict(sorted(files.items())),'file_count':len(files),'selected_source':{'path':str(H/'resolve.draft02.py'),'sha256':files[str(H/'resolve.draft02.py')]},'author_check_count':78,'actual_production_observation_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def write(p,d):
 with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
m=write(H/'manifest.json',manifest)
freeze={'schema':'promotion_v13_selection_resolution_source_freeze_v1','manifest':m,'selected_source':manifest['selected_source'],'actual_production_observation_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
f=write(H/'freeze.json',freeze)
print(json.dumps({'manifest':m,'freeze':f,'file_count':len(files),'full_port_complete':False},sort_keys=True))
