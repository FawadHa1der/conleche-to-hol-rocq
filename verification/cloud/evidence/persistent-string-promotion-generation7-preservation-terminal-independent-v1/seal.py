import datetime,hashlib,json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-generation7-preservation-terminal-independent-v1')
def desc(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
r=json.loads((H/'review-v2.json').read_bytes());assert desc(H/'review-v2.json')['sha256']=='486cd4666be02f8e19755a48b21285813e07b52beb180e0695bd068999707236'
pins={}
for p,d in r['checked_files'].items():
 row=desc(Path(p));assert row['sha256']==d;pins[p]=row
for original,row in r['retained_copies'].items():
 d=desc(Path(row['retained']['path']));assert d['sha256']==row['original']['sha256']==row['retained']['sha256'];pins[d['path']]=d
for n in ['review-v2.json','exact-command-v2-tool-return.json','seal.py']:
 p=H/n;pins[str(p)]=desc(p)
assert json.loads((H/'exact-command-v2-tool-return.json').read_bytes())['tool_result']['exit_code']==0
assert r['terminal_receipt_resource_review_passed']is True and r['blocking_findings']==[] and r['archive_bytes_read']is False
m=save(H/'manifest.json',{'schema':'persistent_string_promotion_generation7_preservation_terminal_independent_manifest_v1','files':dict(sorted(pins.items())),'file_count':len(pins),'archive_bytes_read':False,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False})
f=save(H/'freeze.json',{'schema':'persistent_string_promotion_generation7_preservation_terminal_independent_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':m,'review':{'path':str(H/'review-v2.json'),'sha256':desc(H/'review-v2.json')['sha256']},'finite_files_verified':len(pins),'terminal_receipt_resource_review_passed':True,'independent_archive_hash_performed':False,'independent_archive_decode_performed':False,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False})
print(json.dumps({'manifest':m,'freeze':f,'finite_files':len(pins),'full_port_complete':False},sort_keys=True))

