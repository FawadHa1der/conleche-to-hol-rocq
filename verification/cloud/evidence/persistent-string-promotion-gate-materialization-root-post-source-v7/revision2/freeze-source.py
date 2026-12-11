"""Freeze finite generator and retained metadata; no operational helper executes."""
import hashlib,json
from pathlib import Path
H=Path(__file__).parent;C=H.parents[2];files={};sizes={}
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.py','.json','.md')
 b=p.read_bytes();s=digest(b);assert h is None or h==s;files[str(p)]=s;sizes[str(p)]=len(b);return b
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
report=json.loads(read(H/'source-checks.json'));assert report['check_count']==34 and report['actual_post_source_generated']is False
for p,h in report['checked_source_metadata'].items():read(p,h)
derivation=json.loads(read(H/'derivation.json'))
for row in derivation['retained_evidence']:read(row['path'],row['sha256'])
for p in sorted(H.iterdir()):
 if p.is_file():read(p)
manifest={'schema':'promotion_v7_post_generator_source_manifest_v1','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'runtime_executed':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'source-manifest.json'
with p.open('xb')as f:f.write(encode(manifest))
freeze={'schema':'promotion_v7_post_generator_source_freeze_v1','manifest':{'path':str(p),'sha256':digest(p.read_bytes())},'generator':{'path':str(H/'build-source.py'),'sha256':files[str(H/'build-source.py')]},'fragment':{'path':str(H/'current_base.py'),'sha256':files[str(H/'current_base.py')]},'checks':34,'actual_source_parameters_resolved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'source-freeze.json'
with p.open('xb')as f:f.write(encode(freeze))
print(json.dumps({'manifest_sha256':freeze['manifest']['sha256'],'freeze_sha256':digest(p.read_bytes()),'files':len(files),'generator':freeze['generator'],'fragment':freeze['fragment'],'full_port_complete':False},sort_keys=True))
