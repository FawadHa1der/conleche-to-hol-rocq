"""Freeze finite actual metadata review without copying large original artifacts."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=R/'verification/cloud/evidence/persistent-string-promotion-v7-launch-actual-metadata-independent-v1'
def desc(p):
 h=hashlib.sha256();n=0
 with p.open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b);n+=len(b)
 return {'path':str(p),'root_relative_path':str(p.relative_to(R)),'sha256':h.hexdigest(),'bytes':n}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
r=json.loads((H/'review.json').read_bytes());assert desc(H/'review.json')['sha256']=='d4040925107c2f3b57e8c055b13fa66c7f4e5826961d17b561f32b254b33e8fe'
pins={}
for p,d in r['rehashed_in_place'].items():
 row=desc(Path(p));assert row['sha256']==d['sha256']and row['bytes']==d['bytes'];pins[p]=row
for original,d in r['retained_copies'].items():
 row=desc(Path(d['retained']['path']));assert row['sha256']==d['original']['sha256']==d['retained']['sha256']and row['bytes']==d['retained']['bytes'];pins[row['path']]=row
for name in ['review.json','review-tool-return-collection.json','review-attempt01.py','review-attempt02.py','review-attempt01-tool-return.json','review-attempt02-tool-return.json','seal.py']:
 p=H/name;pins[str(p)]=desc(p)
calls=json.loads((H/'review-tool-return-collection.json').read_bytes())
assert calls['collections'][-1]['tool_result']['exit_code']==0
assert r['actual_metadata_review_passed']is True and r['blocking_findings']==[]and r['full_port_complete']is False
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_v7_launch_independent_actual_metadata_manifest_v1','files':dict(sorted(pins.items())),'file_count':len(pins),'direct_rehashed_metadata_source_count':len(r['rehashed_in_place']),'retained_small_copy_count':len(r['retained_copies']),'large_metadata_copied':False,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_v7_launch_independent_actual_metadata_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'review':{'path':str(H/'review.json'),'sha256':desc(H/'review.json')['sha256']},'finite_files_verified':len(pins),'actual_metadata_review_passed':True,'independent_physical_reread_performed':False,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'finite_files':len(pins),'retained_small_files':len(r['retained_copies']),'retained_small_bytes':r['retained_small_bytes'],'full_port_complete':False},sort_keys=True))

