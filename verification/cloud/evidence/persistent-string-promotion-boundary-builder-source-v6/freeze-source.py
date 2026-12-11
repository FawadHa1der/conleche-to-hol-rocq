"""Freeze the finite inert materializer packet; source and metadata only."""
import ast,hashlib,json
from pathlib import Path
H=Path(__file__).parent;files={}
def add(p,h=None):
 p=Path(p);b=p.read_bytes();sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h,str(p)
 if str(p)in files:assert files[str(p)]['sha256']==sha
 files[str(p)]={'sha256':sha,'bytes':len(b)};return b
cons=json.loads(add(H/'conservation.json'));tests=json.loads(add(H/'source-test-results.json'))
for value in (cons['checked_source_files'],tests['checked_source_files']):
 for p,h in value.items():add(p,h)
owned=['build-source.py','test-source.py','finalize-source.py','materialize_boundary.draft.py','conservation.json','source-test-results.json','CONTRACT.md','build-tool-collection.json','test-tool-collection.json','freeze-source.py']
for name in owned:
 b=add(H/name)
 if name.endswith('.py'):ast.parse(b)
assert tests['check_count']==56 and tests['full_prepare_executed']is False and tests['actual_payloads_read']is False
assert cons['changed_functions']==['prepare','retained_pure_functions','source_closure'] and len(cons['unchanged_definitions'])==28
assert not(H/'materialize_boundary.py').exists() and not(H/'source-finalization.json').exists()
source=(H/'materialize_boundary.draft.py').read_text();node=next(n for n in ast.parse(source).body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES');sources=ast.literal_eval(node.value)
assert [k for k,v in sources.items()if v[1]is None]==['source_root','source_peer']
manifest={'schema':'promotion_boundary_materializer_v6_inert_source_manifest_v1','checked_files':files,'file_count':len(files),'owned_files':owned,'runtime_payloads_read':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'manifest.json'
with p.open('x')as f:json.dump(manifest,f,indent=2,sort_keys=True);f.write('\n')
manifest_ref={'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
freeze={'schema':'promotion_boundary_materializer_v6_inert_source_freeze_v1','manifest':manifest_ref,'candidate':cons['candidate'],'finalizer':{'path':str(H/'finalize-source.py'),'sha256':files[str(H/'finalize-source.py')]['sha256']},'source_checks':56,'null_review_pins':['source_root','source_peer'],'changed_functions':cons['changed_functions'],'unchanged_definition_count':28,'actual_prepare_executed':False,'actual_gate_issued':False,'production_finalized_source_created':False,'source_review_passed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'freeze.json'
with p.open('x')as f:json.dump(freeze,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'manifest':manifest_ref,'freeze':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'candidate':cons['candidate'],'checked_files':len(files),'checks':56,'full_port_complete':False}))
