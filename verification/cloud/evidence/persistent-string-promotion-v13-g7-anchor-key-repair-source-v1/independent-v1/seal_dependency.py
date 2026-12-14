"""Separate additive seal for the finite dependency note; old seals unchanged."""
import hashlib,json
from pathlib import Path
P=Path(__file__).parent
names=['dependency_note.py','dependency-note.json','dependency-tool-return.json','seal_dependency.py']
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def ref(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def put(name,obj):
 b=(json.dumps(obj,sort_keys=True,indent=2)+'\n').encode()
 with(P/name).open('xb')as f:f.write(b)
 return ref(P/name)
note=json.loads((P/'dependency-note.json').read_bytes());pins=dict(note['checked_files'])
for name in names:
 r=ref(P/name);pins[r['path']]=r['sha256']
m=put('dependency-manifest.json',{'schema':'promotion_v13_g7_repair_dependency_note_manifest_v1','checked_files':dict(sorted(pins.items())),'additive_note_file_allowlist':names+['dependency-manifest.json','dependency-freeze.json','dependency-seal-tool-return.json'],'prior_frozen_artifacts_unchanged':True,'source_dependency_analysis_only':True,**F})
f=put('dependency-freeze.json',{'schema':'promotion_v13_g7_repair_dependency_note_freeze_v1','manifest':m,'note':ref(P/'dependency-note.json'),'checks':21,'source_metadata_files':8,'generated_sources_or_parameters':False,'any_reviewed_source_executed':False,'not_a_recursive_final_audit':True,'runtime_admission':False,**F})
print(json.dumps({'manifest':m,'freeze':f,'pins':len(pins),**F},sort_keys=True))
