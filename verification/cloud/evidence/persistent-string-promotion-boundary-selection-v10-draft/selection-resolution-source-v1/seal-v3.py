"""Additive source03 seal; no runtime job or physical payload capture."""
import hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/selection-resolution-source-v1');files={}
def add(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h
 assert len(b)<=32*2**20;assert str(p)not in files or files[str(p)]==d;files[str(p)]=d;return b
old=json.loads(add(H/'manifest.json','f028118ad3e6dc1f70131066c51a0b9746159420799594f48e635d056ed954b4'))
for p,h in old['files'].items():add(p,h)
add(H/'freeze.json','d64b010974b6d842942270d02b32eabc14ed41a4e9495f567f97f674cd50c251')
for name in ('seal-tool-return.json','resolve.draft03.py','test_resolve_v3.py','correction-v3.json','source-checks-v3.json','tests-v3-tool-return.json','SELECTED-v3.md','seal-v3.py'):add(H/name)
assert files[str(H/'resolve.draft03.py')]=='f6db91a2185e5458c7fb137eea9742e3fe833ca7e3727512899aa82e89d08e04'
report=json.loads((H/'source-checks-v3.json').read_bytes());assert report['check_count']==78 and report['actual_production_declaration_or_census_performed']is False
selected={'path':str(H/'resolve.draft03.py'),'sha256':files[str(H/'resolve.draft03.py')]}
manifest={'schema':'promotion_v13_selection_resolution_source_manifest_v1','files':dict(sorted(files.items())),'file_count':len(files),'selected_source':selected,'author_check_count':78,'actual_production_observation_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def write(p,d):
 with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
m=write(H/'manifest-v3.json',manifest)
f=write(H/'freeze-v3.json',{'schema':'promotion_v13_selection_resolution_source_freeze_v1','manifest':m,'selected_source':selected,'actual_production_observation_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'file_count':len(files),'full_port_complete':False},sort_keys=True))
