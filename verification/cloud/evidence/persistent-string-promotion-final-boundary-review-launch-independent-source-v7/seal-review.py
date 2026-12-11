"""Seal bounded independent source review and exact retained attempts."""
from pathlib import Path
import hashlib,json
O=Path(__file__).parent;C=O.parents[1];files={};sizes={}
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20;b=p.read_bytes();s=digest(b);assert h is None or h==s;files[str(p)]=s;sizes[str(p)]=len(b);return b
def save(p,v):
 with p.open('x')as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
report=json.loads(read(O/'review.json','1972fd377d38ca6d9e44b90430bae0f07bf106be353d71680eba3a2843d96f1a'));assert report['source_review_passed']is True and report['blocking_findings']==[]and report['check_count']==53
for p,h in report['checked_files'].items():read(p,h)
for p in sorted(O.iterdir()):
 if p.is_file():read(p)
manifest={'schema':'persistent_string_promotion_final_boundary_review_launch_independent_source_manifest_v7','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'retained_first_attempt_scope':'Peer initially compared inert null template descriptors before modeling unchanged issuer-time metadata binding; exact refusal and source retained. Only peer assertion corrected; no operational source changed.','source_only':True,'operational_helpers_executed':False,'proof_acceptance':False,'full_port_complete':False};save(O/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_final_boundary_review_launch_independent_source_freeze_v7','manifest':{'path':str(O/'manifest.json'),'sha256':digest((O/'manifest.json').read_bytes())},'review':{'path':str(O/'review.json'),'sha256':digest((O/'review.json').read_bytes())},'checks':53,'source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};save(O/'freeze.json',freeze)
print(json.dumps({'review':freeze['review'],'manifest_sha256':freeze['manifest']['sha256'],'freeze_sha256':digest((O/'freeze.json').read_bytes()),'files':len(files),'source_review_passed':True,'full_port_complete':False},sort_keys=True))
