"""Freeze finite independent held-draft review; metadata only."""
import datetime,hashlib,json
from pathlib import Path
H=Path(__file__).parent
files={}
for name in ('review.py','review.json','review-tool-collection.json','freeze.py'):
 p=H/name;b=p.read_bytes();files[str(p)]={'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
review=json.loads((H/'review.json').read_text());assert review['check_count']==95 and review['source_review_passed_for_held_scope']is True and review['production_integration_review_passed']is False
manifest={'schema':'promotion_v11_held_independent_source_manifest_v1','files':files,'file_count':4,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'manifest.json'
with p.open('x')as f:json.dump(manifest,f,sort_keys=True,indent=2);f.write('\n')
ref={'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
freeze={'schema':'promotion_v11_held_independent_source_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':ref,'review':{'path':str(H/'review.json'),'sha256':files[str(H/'review.json')]['sha256']},'independent_checks':95,'status':'HELD','source_review_passed_for_held_scope':True,'production_integration_review_passed':False,'runtime_payloads_opened':False,'actual_jobs_started':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'freeze.json'
with p.open('x')as f:json.dump(freeze,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'manifest':ref,'freeze':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'checks':95,'full_port_complete':False}))
