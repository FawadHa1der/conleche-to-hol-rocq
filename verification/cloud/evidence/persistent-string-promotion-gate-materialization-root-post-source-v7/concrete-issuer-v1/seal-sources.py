"""Seal concrete source-only launch helpers; never import their top-level code."""
from pathlib import Path
import ast,hashlib,json,stat
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-final-absence-source-setup-v7/concrete-source-v1'
W=E/'persistent-string-promotion-gate-materialization-root-post-source-v7/concrete-issuer-v1'
def digest(b):return hashlib.sha256(b).hexdigest()
def encode(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def save(p,v):
 with p.open('xb')as f:f.write(encode(v))
def definitions(b):
 s=b.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def seal(O,kind):
 files={};sizes={};checks=[]
 def read(p,h=None):
  p=Path(p);q=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(q.st_mode)and q.st_nlink==1 and p.resolve()==p and 0<q.st_size<=16*2**20
  b=p.read_bytes();sha=digest(b);assert h is None or h==sha;files[str(p)]=sha;sizes[str(p)]=len(b);return b
 def check(name,v):
  assert v,name;checks.append(name)
 params=json.loads(read(O/'parameters.json'));anchors=json.loads(read(O/'anchor-validation.json'))
 for p,h in anchors['checked_files'].items():read(p,h)
 for p in [O/'generation-tool-return.json',O/'parameters-tool-return.json',Path(__file__)]:read(p)
 if kind=='absence':
  out=E/'persistent-string-promotion-final-absence-root-launch-v7';old=E/'persistent-string-promotion-final-absence-root-launch-v6'
  report=json.loads(read(out/'source-generation.json'));outputs=report['sources']
  check('all three actual source parameters bound',len(params)==3 and all(type(v)is str and len(v)==64 for v in params.values()))
  check('prepared result and actual acceptance match selected descriptors',params['prepared_result_sha256']==anchors['checked_files'][str(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json')]and params['actual_capture_acceptance_sha256']==anchors['checked_files'][str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json')])
  for n,r in outputs.items():
   b=read(r['path'],r['sha256']);prior=read(old/n);compile(b,r['path'],'exec',dont_inherit=True,optimize=0)
   check(n+' all helper definitions byte conserved',definitions(b)==definitions(prior))
   check(n+' inverse literal-only conservation',report['conservation'][n]['inverse_substitution_byte_identical']is True)
  for p in [E/'persistent-string-promotion-final-absence-source-setup-v7/build-launch-source.py',E/'persistent-string-promotion-final-absence-source-setup-v7/setup-manifest.json',E/'persistent-string-promotion-final-absence-source-setup-independent-v7/review.json',E/'persistent-string-promotion-final-absence-source-v6/collector.py',E/'persistent-string-promotion-final-absence-source-v6/command-template.json',E/'persistent-string-promotion-final-absence-source-v6/root-disposition-template.json',E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json']:read(p)
 else:
  out=E/'persistent-string-promotion-gate-materialization-root-launch-v7';old=E/'persistent-string-promotion-gate-materialization-root-launch-v6'
  report=json.loads(read(out/'issue-source-conservation.json','64ad4a97202822a374804b54921ef6ae82a13d6b5a084d89146e18d20037cf37'));outputs={str(Path(p).name):{'path':p,'sha256':h}for p,h in report['files'].items()}
  for row in report['source_descriptors'].values():read(row['path'],row['sha256'])
  for n,r in outputs.items():
   b=read(r['path'],r['sha256']);prior=read(old/n);compile(b,r['path'],'exec',dont_inherit=True,optimize=0)
   check('all three issuer helper definitions byte conserved',definitions(b)==definitions(prior)and len(definitions(b))==3)
   check('exact 16382 count and unchanged 2GiB bound',b.count(b'assert expected_count<=16382 and expected_bytes<=2*2**30')==1)
  check('exact count-only successor substitution declared',report['literal_substitutions'][0]=={'old':'expected_count<=8190','new':'expected_count<=16382','count':1})
  check('exact actual acceptance bound',params['descriptors']['preparation_acceptance']['sha256']=='a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1')
  for p in [E/'persistent-string-promotion-gate-materialization-root-post-source-v7/revision2/build-source.py',E/'persistent-string-promotion-gate-materialization-root-post-source-v7/revision2/source-freeze.json',E/'persistent-string-promotion-gate-materialization-root-post-independent-source-v7/revision2/review.json',C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v7.json']:read(p)
 check('no operational authority claimed',report['proof_acceptance']is report['full_port_complete']is report['execution_authorization']is False)
 check('585 leaders and59 controls bound from actualprepared metadata',anchors['leaders']==585 and anchors['controls']==59 and anchors['complete_input_count']==13201)
 result={'schema':'promotion_v7_concrete_'+kind+'_launch_source_checks_v1','checks':checks,'check_count':len(checks),'checked_files':files.copy(),'outputs':outputs,'source_helpers_compiled_as_syntax_only':True,'operational_helper_executed':False,'current_absence_observed':False,'proof_acceptance':False,'full_port_complete':False}
 save(O/'source-checks.json',result);read(O/'source-checks.json')
 manifest={'schema':'promotion_v7_concrete_'+kind+'_launch_source_manifest_v1','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'operational_helper_executed':False,'proof_acceptance':False,'full_port_complete':False}
 save(O/'manifest.json',manifest)
 freeze={'schema':'promotion_v7_concrete_'+kind+'_launch_source_freeze_v1','manifest':{'path':str(O/'manifest.json'),'sha256':digest((O/'manifest.json').read_bytes())},'outputs':outputs,'checks':len(checks),'independent_source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 save(O/'freeze.json',freeze)
 return {'kind':kind,'manifest_sha256':freeze['manifest']['sha256'],'freeze_sha256':digest((O/'freeze.json').read_bytes()),'files':len(files),'checks':len(checks),'outputs':outputs,'full_port_complete':False}
if __name__=='__main__':
 print(json.dumps({'packets':[seal(A,'absence'),seal(W,'writer_issue')]},sort_keys=True))
