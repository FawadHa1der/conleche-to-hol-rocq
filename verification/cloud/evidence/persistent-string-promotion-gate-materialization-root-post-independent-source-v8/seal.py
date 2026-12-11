import datetime,hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-root-post-independent-source-v8')
def desc(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
r=json.loads((H/'review.json').read_bytes());assert desc(H/'review.json')['sha256']=='4183b6231c9059b4bef2c230f8946d19e3b9228bf321def1b5eed999ec63a66a'
pins={}
for p,d in r['checked_files'].items():
 v=desc(Path(p));assert v['sha256']==d;pins[p]=v
for p in [H/'review.json',H/'review-tool-return.json',Path(__file__)]:pins[str(p)]=desc(p)
assert json.loads((H/'review-tool-return.json').read_bytes())['tool_result']['exit_code']==0
assert r['generator_review_passed']is True and r['blocking_findings']==[] and r['final_concrete_source_review_pending']is True
m=save(H/'manifest.json',{'schema':'persistent_string_promotion_root_post_generator_independent_source_manifest_v8','files':dict(sorted(pins.items())),'file_count':len(pins),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
f=save(H/'freeze.json',{'schema':'persistent_string_promotion_root_post_generator_independent_source_freeze_v8','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':m,'review':{'path':str(H/'review.json'),'sha256':desc(H/'review.json')['sha256']},'finite_files_verified':len(pins),'generator_review_passed':True,'final_concrete_source_review_pending':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'finite_files':len(pins),'full_port_complete':False},sort_keys=True))

