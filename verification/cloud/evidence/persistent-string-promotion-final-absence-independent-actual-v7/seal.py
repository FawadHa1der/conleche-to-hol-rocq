import datetime,hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-independent-actual-v7')
def desc(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
r=json.loads((H/'review.json').read_bytes());assert desc(H/'review.json')['sha256']=='dbd57d1ca0f0a84f23279c6aa80c35bf1bf9a6a4236adc6c92dc27a6dc92cc82'
pins={}
for p,d in r['checked_files'].items():
 v=desc(Path(p));assert v['sha256']==d;pins[p]=v
for p in [H/'review.json',H/'review-tool-return.json',Path(__file__)]:pins[str(p)]=desc(p)
t=json.loads((H/'review-tool-return.json').read_bytes());assert t['tool_result']['exit_code']==0
assert r['retained_metadata_review_passed']is True and r['blocking_findings']==[] and r['independent_physical_reobservation_performed']is False
m=save(H/'manifest.json',{'schema':'persistent_string_promotion_final_absence_independent_retained_actual_manifest_v7','files':dict(sorted(pins.items())),'file_count':len(pins),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
f=save(H/'freeze.json',{'schema':'persistent_string_promotion_final_absence_independent_retained_actual_freeze_v7','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':m,'review':{'path':str(H/'review.json'),'sha256':desc(H/'review.json')['sha256']},'finite_files_verified':len(pins),'retained_metadata_review_passed':True,'new_process_scan_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':m,'freeze':f,'finite_files':len(pins),'full_port_complete':False},sort_keys=True))

