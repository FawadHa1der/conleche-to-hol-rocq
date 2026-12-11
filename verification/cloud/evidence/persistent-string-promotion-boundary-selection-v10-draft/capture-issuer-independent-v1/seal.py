"""Seal exact held concrete issuer source review; no operational issuer call."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');O=Path(__file__).parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
review=json.loads((O/'review.json').read_bytes())
assert sha(O/'review.json')=='965758d37f7cc519f3e75bdbead18d4a2937f91f5d45f9dd28a9a4bcc2946bed'
assert review['source_review_passed']is True and review['check_count']==162 and review['blocking_findings']==[]
files=dict(review['checked_files']);own=['review.py','directory-contract.json','review.json','review-tool-return.json','seal.py']
for name in own:files[str(O/name)]=sha(O/name)
for path,h in files.items():assert sha(Path(path))==h
sizes={path:Path(path).stat().st_size for path in files}
flags={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def save(p,value):
 with p.open('x')as f:json.dump(value,f,sort_keys=True,indent=2);f.write('\n')
 return {'path':str(p),'sha256':sha(p)}
ref={'path':str(O/'review.json'),'sha256':sha(O/'review.json')}
manifest=save(O/'manifest.json',{'schema':'promotion_v13_concrete_capture_issuer_independent_manifest_v1','review':ref,'files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'total_bytes':sum(sizes.values()),**flags})
freeze=save(O/'freeze.json',{'schema':'promotion_v13_concrete_capture_issuer_independent_freeze_v1','review':ref,'manifest':manifest,'source':review['source'],'future_operational_source':review['future_operational_source'],'source_review_passed':True,**flags})
with(O/'commit-allowlist.txt').open('x')as f:f.write(''.join(str((O/n).relative_to(R))+'\n'for n in [*own,'manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json']))
print(json.dumps({'review':ref,'manifest':manifest,'freeze':freeze,'file_count':len(files),'total_bytes':sum(sizes.values()),'candidate_imported_or_executed':False,'full_port_complete':False},sort_keys=True))
