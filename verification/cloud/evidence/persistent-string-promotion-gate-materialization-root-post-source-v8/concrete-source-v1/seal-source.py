"""Freeze exact generated source bytes and bounded review context; no operational calls."""
import ast,hashlib,json
from pathlib import Path
O=Path(__file__).parent;H=O.parent;C=H.parents[1];E=C/'evidence';OUT=E/'persistent-string-promotion-gate-materialization-root-launch-v8';OLD=E/'persistent-string-promotion-gate-materialization-root-launch-v7';files={};sizes={};checks=[]
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20;b=p.read_bytes();d=digest(b);assert h is None or h==d;files[str(p)]=d;sizes[str(p)]=len(b);return b
def check(n,v):
 assert v,n;checks.append(n)
def defs(b):return {n.name:ast.get_source_segment(b.decode(),n)for n in ast.parse(b).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def save(p,v):
 with p.open('x')as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
params=json.loads(read(O/'parameters.json','0d9581766181edab9353a09169a9a29270159ed13d82b58c4b23015d50c87cbb'))
for r in params['descriptors'].values():read(r['path'],r['sha256'])
outputs={}
for stage in ('post','issue'):
 report=json.loads(read(OUT/(stage+'-source-conservation.json')))
 for p,h in report['files'].items():outputs[p]=h;read(p,h)
 check(stage+' exact generator and parameters bound',report['generator']=={'path':str(H/'build-source.py'),'sha256':'df0481aa9fbf5a6068659390511bc8b52e663de4f2a5cbd281b5b1c69314ae88'}and report['parameters']=={'path':str(O/'parameters.json'),'sha256':files[str(O/'parameters.json')]})
for name,count in [('review-writer.py',26),('issue-request.py',3),('build-post-request.py',1)]:
 old=read(OLD/name);new=read(OUT/name,outputs[str(OUT/name)]);compile(new,str(OUT/name),'exec',dont_inherit=True,optimize=0);check(name+' all function bytes unchanged',defs(old)==defs(new)and len(defs(new))==count)
t=json.loads(read(OUT/'post-command-template.json'));prior=json.loads(read(OLD/'post-command-template.json'))
check('same isolated ten-argument post loader/two late hashes',t['argv'][:5]==prior['argv'][:5]and len(t['argv'])==10 and t['argv'][-2:]==[None,None])
check('actual accepted preparation and V12 guard unchanged',params['descriptors']['preparation_acceptance']['sha256']=='a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1'and params['descriptors']['guard_command']['sha256']=='c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
for p in [H/'build-source.py',H/'current_base.py',H/'source-manifest.json',H/'source-freeze.json',E/'persistent-string-promotion-gate-materialization-root-post-independent-source-v8/review.json',C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json',C/'persistent-string-promotion-boundary-v7-refusal-independent-review-v1.json']:read(p)
for p in sorted(O.iterdir()):
 if p.is_file():read(p)
result={'schema':'promotion_v8_concrete_post_and_issuer_source_checks_v1','checks':checks,'check_count':len(checks),'checked_files':files.copy(),'outputs':outputs,'operational_helpers_executed':False,'proof_acceptance':False,'full_port_complete':False};save(O/'source-checks.json',result);read(O/'source-checks.json')
manifest={'schema':'promotion_v8_concrete_post_and_issuer_source_manifest_v1','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'runtime_executed':False,'proof_acceptance':False,'full_port_complete':False};save(O/'manifest.json',manifest)
freeze={'schema':'promotion_v8_concrete_post_and_issuer_source_freeze_v1','manifest':{'path':str(O/'manifest.json'),'sha256':digest((O/'manifest.json').read_bytes())},'outputs':outputs,'checks':len(checks),'independent_source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};save(O/'freeze.json',freeze)
print(json.dumps({'outputs':outputs,'manifest_sha256':freeze['manifest']['sha256'],'freeze_sha256':digest((O/'freeze.json').read_bytes()),'files':len(files),'checks':len(checks),'full_port_complete':False},sort_keys=True))
