"""Freeze finite independent source evidence; no operational helper invocation."""
import argparse,hashlib,json
from pathlib import Path
O=Path(__file__).parent;C=O.parents[1];files={};sizes={}
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()and p.stat().st_size<=64*2**20
 b=p.read_bytes();d=sha(b);assert h is None or h==d;files[str(p)]=d;sizes[str(p)]=len(b);return b
def save(p,v):
 with p.open('x')as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
p=argparse.ArgumentParser();p.add_argument('--review-sha256',required=True);args=p.parse_args()
report=json.loads(read(O/'review.json',args.review_sha256));assert report['source_review_passed']is True and report['blocking_findings']==[]
for p,h in report['checked_files'].items():read(p,h)
for p in sorted(O.iterdir()):
 if p.is_file():read(p)
manifest={'schema':'persistent_string_promotion_final_boundary_review_launch_independent_source_manifest_v8','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'retained_first_attempt_scope':'Peer initially used16MiB for its own finite metadata reader; accepted preparation-v9/input-inventory.json is18683999bytes. Exact refusal and source retained. Only peer reader changed to64MiB for the fixed finite declared metadata set; no operational source or limits changed.','source_only':True,'operational_helpers_executed':False,'proof_acceptance':False,'full_port_complete':False};save(O/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_final_boundary_review_launch_independent_source_freeze_v8','manifest':{'path':str(O/'manifest.json'),'sha256':sha((O/'manifest.json').read_bytes())},'review':{'path':str(O/'review.json'),'sha256':args.review_sha256},'checks':report['check_count'],'source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};save(O/'freeze.json',freeze)
print(json.dumps({'review':freeze['review'],'manifest_sha256':freeze['manifest']['sha256'],'freeze_sha256':sha((O/'freeze.json').read_bytes()),'files':len(files),'source_review_passed':True,'full_port_complete':False},sort_keys=True))
