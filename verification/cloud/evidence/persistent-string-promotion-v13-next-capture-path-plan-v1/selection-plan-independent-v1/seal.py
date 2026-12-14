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
j=json.loads(read(O/'review-v2.json','125ffc4bee3463b9ada826256ae2b12c63e5bb28fb5a3dbf1362b15db070cbdc'))
assert j['source_plan_review_passed']is True and j['blocking_findings']==[]and j['check_count']==212
assert j['oldSC_reconstructed_count']==15714 and j['retained_new_union_without_new_static_descriptors_equals_oldSC']is True
for p,h in j['checked_source_metadata'].items():read(p,h)
for name in ['review.py','review.json','tool-return-v1.json','tool-return-v2.json','seal.py']:read(O/name)
t=json.loads(read(O/'tool-return-v2.json'));assert t['result']['exit_code']==0 and t['result']['chunk_id']=='b5f422'
manifest=save(O/'manifest.json',{'schema':'promotion_v13_next_capture_selection_plan_peer_manifest_v1','files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'total_bytes':sum(sizes.values()),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(O/'freeze.json',{'schema':'promotion_v13_next_capture_selection_plan_peer_freeze_v1','manifest':manifest,'review':{'path':str(O/'review-v2.json'),'sha256':files[str(O/'review-v2.json')]},'source_plan_review_passed':True,'all_files_rehashed':True,'actual_new_selection_or_generator_run':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
paths=[str(p.relative_to(R))for p in O.iterdir()if p.is_file()]+[str((O/'commit-allowlist.txt').relative_to(R))]
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(paths))+'\n')
print(json.dumps({'manifest':manifest,'freeze':freeze,'files':len(files),'commit_paths':len(paths),'full_port_complete':False},sort_keys=True))
