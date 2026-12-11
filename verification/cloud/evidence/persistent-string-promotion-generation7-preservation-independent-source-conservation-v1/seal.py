import datetime,hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-generation7-preservation-independent-source-conservation-v1')
def desc(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
r=json.loads((H/'review.json').read_bytes());assert desc(H/'review.json')['sha256']=='233a9b47404ba22d5d66d459f4e23197f033c864bd6889c62865b374b1e4d8b9'
pins={}
for p,d in r['checked_files'].items():
 row=desc(Path(p));assert row['sha256']==d;pins[p]=row
for n in ['review.json','review-tool-return.json','review-attempt01.py','review-attempt01-tool-return.json','seal.py']:
 p=H/n;pins[str(p)]=desc(p)
assert json.loads((H/'review-tool-return.json').read_bytes())['tool_result']['exit_code']==0
assert r['source_conservation_review_passed']is True and r['blocking_findings']==[]
m=save(H/'manifest.json',{'schema':'persistent_string_promotion_generation7_preservation_independent_source_conservation_manifest_v1','files':dict(sorted(pins.items())),'file_count':len(pins),'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False})
f=save(H/'freeze.json',{'schema':'persistent_string_promotion_generation7_preservation_independent_source_conservation_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':m,'review':{'path':str(H/'review.json'),'sha256':desc(H/'review.json')['sha256']},'finite_files_verified':len(pins),'source_conservation_review_passed':True,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False})
print(json.dumps({'manifest':m,'freeze':f,'finite_files':len(pins),'full_port_complete':False},sort_keys=True))

