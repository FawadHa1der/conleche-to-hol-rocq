import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=Path(__file__).parent
def raw(p):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=32*2**20;return b
def sha(p):return hashlib.sha256(raw(p)).hexdigest()
def save(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
p=D/'review.json';assert sha(p)=='b513d00b1063c2c1633d50d4c4582eed052bff1f932bcd9d919ba6a88d960653'
review=json.loads(raw(p));assert review['retained_metadata_and_arithmetic_review_passed']is True and review['final_phase_budget_admitted']is False
files=dict(review['checked_source_and_metadata'])
for path,h in files.items():assert sha(path)==h
for name in ['review.py','review.json','tool-return.json','seal.py']:files[str(D/name)]=sha(D/name)
manifest={'schema':'promotion_v13_advisory_width_observation_review_manifest_v1','files':dict(sorted(files.items())),'file_count':len(files),'source_metadata_bytes':sum(len(raw(p))for p in files),'payload_or_repeat_stat_operation':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'manifest.json',manifest)
freeze={'schema':'promotion_v13_advisory_width_observation_review_freeze_v1','manifest':{'path':str(D/'manifest.json'),'sha256':sha(D/'manifest.json')},'review':{'path':str(D/'review.json'),'sha256':sha(D/'review.json')},'retained_source_metadata_review_passed':True,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'freeze.json',freeze)
names=['review.py','review.json','tool-return.json','seal.py','manifest.json','freeze.json','seal-tool-return.json','commit-allowlist.txt']
with (D/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(str((D/n).relative_to(R))for n in sorted(names))+'\n')
print(json.dumps({'manifest_sha256':sha(D/'manifest.json'),'freeze_sha256':sha(D/'freeze.json'),'source_metadata_files':len(files),'commit_files':len(names),'commit_allowlist_sha256':sha(D/'commit-allowlist.txt'),'final_phase_admitted':False,'full_port_complete':False},sort_keys=True))
