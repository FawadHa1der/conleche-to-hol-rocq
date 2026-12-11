"""Seal finite independent source review, retaining the failed peer harness."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=Path(__file__).parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
review=json.loads((H/'review.json').read_bytes())
assert sha(H/'review.json')=='6db3151fc932c8ae1fb1e7ba66dacf4b46900d27b5b6304c42a053039a89630a'
assert review['source_review_passed']is True and review['blocking_findings']==[]and review['check_count']==360
own=['review.py','attempt01-tool-return.json','review-v2.py','review.json','review-v2-tool-return.json','SCOPE.md','seal.py']
files=dict(review['checked_files'])
for name in own:files[str(H/name)]=sha(H/name)
for path,expected in files.items():assert sha(Path(path))==expected
sizes={path:Path(path).stat().st_size for path in files}
flags={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def save(p,value):
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':sha(p)}
ref={'path':str(H/'review.json'),'sha256':sha(H/'review.json')}
manifest=save(H/'manifest.json',{'schema':'promotion_v13_boundary_control_independent_manifest_v1','canonical_review':ref,'files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'total_bytes':sum(sizes.values()),**flags})
freeze=save(H/'freeze.json',{'schema':'promotion_v13_boundary_control_independent_freeze_v1','review':ref,'manifest':manifest,'selected_source':review['source'],'selected_fragment':review['fragment'],'source_review_passed':True,**flags})
with(H/'commit-allowlist.txt').open('x')as f:f.write(''.join(str((H/name).relative_to(R))+'\n'for name in [*own,'manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json']))
print(json.dumps({'review':ref,'manifest':manifest,'freeze':freeze,'file_count':len(files),'total_bytes':sum(sizes.values()),'source_review_passed':True,'actual_control_invoked':False},sort_keys=True))
