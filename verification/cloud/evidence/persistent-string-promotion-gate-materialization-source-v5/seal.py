import datetime,hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-source-v5')
def desc(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
context=json.loads((H/'source-context.json').read_bytes());generation=json.loads((H/'source-generation.json').read_bytes());checks=json.loads((H/'source-checks.json').read_bytes())
pins={}
for p,d in context['checked_files'].items():
 v=desc(Path(p));assert v['sha256']==d;pins[p]=v
for p in H.iterdir():
 assert p.is_file(),p
 pins[str(p)]=desc(p)
for d in generation['sources'].values():assert pins[d['path']]['sha256']==d['sha256']
for name in ['generation-tool-return.json','checks-tool-return.json']:assert json.loads((H/name).read_bytes())['tool_result']['exit_code']==0
assert checks['check_count']==86 and checks['all32_definitions_byte_identical']is True and checks['only8_module_bindings_changed']is True
assert len(context['all24_refusal_checked_files_authenticated'])==24
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_gate_materialization_source_manifest_v5','files':dict(sorted(pins.items())),'file_count':len(pins),'source':generation['sources']['materialize.py'],'refusal_disposition':context['refusal_disposition'],'all24_refusal_checked_files_authenticated':True,'checks':86,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_gate_materialization_source_freeze_v5','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'source':generation['sources']['materialize.py'],'sources':generation['sources'],'finite_files_verified':len(pins),'all32_definitions_byte_identical':True,'only8_module_bindings_changed':True,'independent_source_review_pending':True,'root_source_clearance_pending':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'finite_files':len(pins),'source':generation['sources']['materialize.py'],'full_port_complete':False},sort_keys=True))

