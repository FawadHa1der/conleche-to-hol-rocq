"""Freeze bounded source generator metadata only."""
from pathlib import Path
import hashlib,json
H=Path(__file__).parent;C=H.parents[1];files={};sizes={}
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20;b=p.read_bytes();d=digest(b);assert h is None or h==d;files[str(p)]=d;sizes[str(p)]=len(b);return b
def save(p,v):
 with p.open('x')as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
result=json.loads(read(H/'source-checks.json'));assert result['check_count']==29 and result['actual_runtime_helpers_generated']is False
for p,h in result['checked_files'].items():read(p,h)
d=json.loads(read(H/'derivation.json'));read(d['predecessor_generator']['path'],d['predecessor_generator']['sha256'])
for p in sorted(H.iterdir()):
 if p.is_file():read(p)
manifest={'schema':'promotion_v8_post_generator_source_manifest_v1','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'runtime_helpers_generated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};save(H/'source-manifest.json',manifest)
freeze={'schema':'promotion_v8_post_generator_source_freeze_v1','manifest':{'path':str(H/'source-manifest.json'),'sha256':digest((H/'source-manifest.json').read_bytes())},'generator':{'path':str(H/'build-source.py'),'sha256':files[str(H/'build-source.py')]},'checks':29,'actual_source_parameters_resolved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};save(H/'source-freeze.json',freeze)
print(json.dumps({'generator':freeze['generator'],'manifest_sha256':freeze['manifest']['sha256'],'freeze_sha256':digest((H/'source-freeze.json').read_bytes()),'files':len(files),'full_port_complete':False},sort_keys=True))
