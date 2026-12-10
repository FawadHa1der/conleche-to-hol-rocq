"""Authenticate reviewed source packets; never invoke artifact observation."""
import ast,datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';checked={}
def read(p,expected=None):
 p=Path(p);s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_size<8*2**20
 b=p.read_bytes();h=hashlib.sha256(b).hexdigest();assert expected is None or h==expected,(p,h,expected);checked[str(p)]=h;return b
def doc(p,expected=None):return json.loads(read(p,expected))
peer=doc(C/'hol-stage2-artifact-observer-independent-source-review-v2.json','8ca024d9e4274103e0920baa0a659043c7fbfaba464a7d866e884d132d84cf33')
assert peer['source_review_passed'] and not peer['blocking_findings'] and peer['independent_tests']==14 and peer['author_reproduced_tests']==41
manifests=[(E/'hol-stage2-artifact-observer-source-v2/manifest-v2.json','cc68807286116a48f096950dd0224d13b44a38f853efa1e67cc47b3243b89b4f'),(E/'hol-stage2-artifact-observer-independent-source-v2/manifest-v2.json','be4462c583bb7bb3b89952c17412f7144eb54699d0643243e23957c46225feeb')]
for p,h in manifests:
 d=doc(p,h);total=0
 for name,digest in d['checked_files'].items():total+=len(read(name,digest))
 assert total==d['total_bytes'] and len(d['checked_files'])==d['file_count']
for p,h in [(E/'hol-stage2-artifact-observer-source-v2/freeze-v2.json','e918efda4f3d3abcea233d4288d2fe68a5b50a30f030d4802e49896d8f18a6cb'),(E/'hol-stage2-artifact-observer-independent-source-v2/freeze-v2.json','2fd2a27e9373b5dd1565d6c26f3ee4bff6ad01c8508ee54d2d7743e333ed3837'),(E/'hol-stage2-artifact-observer-source-v2-freeze-tool-collection-v1.json',None),(E/'hol-stage2-artifact-observer-independent-source-v2-freeze-tool-collection-v1.json','ec726f0613aaad9b44fb09c76f9f553aed631b0efed967df7f1f12f01a4d3561')]:doc(p,h)
v1=ast.parse(read(C/'hol_stage2_artifact_observer_v1.py','fec9467d620ba754e253fa1b0adfae7c496eb057c38771a8c131ba4efcd85aff'))
v2=ast.parse(read(C/'hol_stage2_artifact_observer_v2.py','bd9240c00b72f7be9227f7be047847bf71b51f2042fc26f436d2f07dbe6501b6'))
def methods(tree):
 cls=next(x for x in tree.body if isinstance(x,ast.ClassDef)and x.name=='_Capture')
 return {x.name:ast.dump(x,include_attributes=False)for x in cls.body if isinstance(x,ast.FunctionDef)}
a,b=methods(v1),methods(v2);changed={n for n in a if a[n]!=b[n]}
assert changed=={'bind','raw_identity','resolve','open_canonical'}
assert set(b)-set(a)=={'record_identity','entry_identity'}
for n in ['catalog_from_bytes','_observe_with_ops','_production_bytes','activate']:
 x=next(x for x in v1.body if isinstance(x,ast.FunctionDef)and x.name==n);y=next(x for x in v2.body if isinstance(x,ast.FunctionDef)and x.name==n);assert ast.dump(x)==ast.dump(y)
tests=doc(peer['tests']['path'],peer['tests']['sha256']);assert tests['all_passed']and all(x['failures']==x['errors']==0 for x in tests['results'])
p=C/'hol-stage2-artifact-observer-root-source-review-v2.json'
record={'schema':'hol_stage2_artifact_observer_root_source_review_v2','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':checked,'full_source_and_contract_reviewed':True,'source_review_passed':True,'independent_tests':14,'author_tests':41,
 'corrections_reviewed':['anchored component metadata and no-follow descriptor identities','single-leading-slash and forbidden canonical component rejection before IO','child descriptor cleanup ownership before parent close'],
 'conserved':'Closed catalog/output schemas, finite limits, complete hashing/membership/identity checks, two full passes, and closed CLI remain unchanged.',
 'scope':'Source clearance only. Production catalog/activation, native origin, metadata/clock producers, runtime collector and actual terminal remain separate.',
 'ready':False,'execution_authorized':False,'activation_authorized':False,'actual_observer_anchor':None,'actual_terminal_anchor':None,'proof_acceptance':False,'full_port_complete':False}
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_file_count':len(checked),'source_review_passed':True,'full_port_complete':False}))
