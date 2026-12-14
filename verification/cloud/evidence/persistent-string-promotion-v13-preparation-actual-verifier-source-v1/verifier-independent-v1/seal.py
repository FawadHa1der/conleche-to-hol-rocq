"""Freeze independent pure verifier source review; no runtime verification."""
import hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';O=Path(__file__).parent
files={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<16*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h;files[str(p)]=sha;sizes[str(p)]=len(b);return b
def save(p,j):
 b=(json.dumps(j,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
review=json.loads(read(O/'review.json','7217065100f9c54f30eb88091d1f9d8836ca6e614f90cf7d95863444ed1479e9'))
assert review['source_review_passed']is True and review['blocking_findings']==[]and review['check_count']==653
assert review['complete_future_actual_verify_called']is False and review['future_actual_acceptance_asserted']is False
for p,h in review['checked_files'].items():read(p,h)
tool=json.loads(read(O/'review-tool-return.json'));assert tool['result']['exit_code']==0 and tool['result']['chunk_id']=='5ae57f'
assert json.loads(tool['result']['output'])['sha256']==files[str(O/'review.json')]
read(Path(__file__))
manifest=save(O/'manifest.json',{'schema':'promotion_v13_preparation_verifier_independent_manifest_v1','files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'total_bytes':sum(sizes.values()),'source_metadata_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(O/'freeze.json',{'schema':'promotion_v13_preparation_verifier_independent_freeze_v1','manifest':manifest,'review':{'path':str(O/'review.json'),'sha256':files[str(O/'review.json')]},'source':review['source'],'all_files_rehashed':True,'source_review_passed':True,'complete_future_actual_verify_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
local=[str(p.relative_to(R))for p in O.iterdir()if p.is_file()];local.append(str((O/'commit-allowlist.txt').relative_to(R)))
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(local))+'\n')
print(json.dumps({'manifest':manifest,'freeze':freeze,'source_metadata_files':len(files),'finite_commit_paths':len(local),'full_port_complete':False},sort_keys=True))
