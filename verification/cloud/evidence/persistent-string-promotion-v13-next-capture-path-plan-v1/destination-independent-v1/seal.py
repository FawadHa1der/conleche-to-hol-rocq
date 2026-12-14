"""Freeze static destination plan and exact source anchors."""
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
j=json.loads(read(O/'analysis.json','a2fe67ec0179bbc34766ec0a5d88981b81bc3939d3e14157a28430ae07455cb0'))
assert j['source_analysis_passed']is True and j['blocking_findings']==[]and j['check_count']==74
assert j['current_destination_absence_checked']is False and j['actual_generator_or_consumer_called']is False
for p,h in j['checked_files'].items():read(p,h)
tool=json.loads(read(O/'tool-return.json'));assert tool['result']['exit_code']==0 and tool['result']['chunk_id']=='dd6324'
assert json.loads(tool['result']['output'])['sha256']==files[str(O/'analysis.json')]
read(O/'analyze.py');read(Path(__file__))
manifest=save(O/'manifest.json',{'schema':'promotion_v13_next_capture_destination_independent_manifest_v1','files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'total_bytes':sum(sizes.values()),'source_metadata_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(O/'freeze.json',{'schema':'promotion_v13_next_capture_destination_independent_freeze_v1','manifest':manifest,'analysis':{'path':str(O/'analysis.json'),'sha256':files[str(O/'analysis.json')]},'all_source_files_rehashed':True,'source_analysis_passed':True,'current_absence_checked':False,'operational_generator_or_consumer_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
local=[str(p.relative_to(R))for p in O.iterdir()if p.is_file()];local.append(str((O/'commit-allowlist.txt').relative_to(R)))
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(local))+'\n')
print(json.dumps({'manifest':manifest,'freeze':freeze,'source_metadata_files':len(files),'finite_commit_paths':len(local),'full_port_complete':False},sort_keys=True))
