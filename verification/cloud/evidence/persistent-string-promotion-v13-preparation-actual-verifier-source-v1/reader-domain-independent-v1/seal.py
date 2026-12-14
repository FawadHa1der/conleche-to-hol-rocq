"""Freeze finite static reader analysis; no runtime source calls."""
import hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';O=Path(__file__).parent
files={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<16*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h;files[str(p)]=sha;sizes[str(p)]=len(b);return b
def save(p,value):
 b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
report=json.loads(read(O/'analysis-v2.json','b2884b561006208ba5b1eed2b682bc853c840697880f0dd09f2a38d9e85c2d01'))
assert report['check_count']==51 and report['source_analysis_passed']is True and report['blocking_findings']==[]
assert len(report['fixed_root_acceptance_domain'])==27
for p,h in report['checked_files'].items():read(p,h)
for name in ['check.py','check-v2.py','analysis.json','label-correction.json','tool-return-v2.json','seal.py']:read(O/name)
tool=json.loads(read(O/'tool-return-v2.json'));assert tool['result']['exit_code']==0 and tool['result']['chunk_id']=='9bcb72'
assert json.loads(tool['result']['output'])['sha256']==files[str(O/'analysis-v2.json')]
manifest=save(O/'manifest.json',{'schema':'promotion_v13_reader_domain_independent_manifest_v1','files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'total_bytes':sum(sizes.values()),'source_metadata_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(O/'freeze.json',{'schema':'promotion_v13_reader_domain_independent_freeze_v1','manifest':manifest,'selected_analysis':{'path':str(O/'analysis-v2.json'),'sha256':files[str(O/'analysis-v2.json')]},'all_files_rehashed':True,'static_domain_and_fictional_terminal_checks':51,'actual_consumer_executed':False,'source_analysis_passed':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
local=[str(p.relative_to(R))for p in O.iterdir()if p.is_file()]
local.append(str((O/'commit-allowlist.txt').relative_to(R)))
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(local))+'\n')
print(json.dumps({'manifest':manifest,'freeze':freeze,'reviewed_source_metadata_files':len(files),'finite_commit_paths':len(local),'full_port_complete':False},sort_keys=True))
