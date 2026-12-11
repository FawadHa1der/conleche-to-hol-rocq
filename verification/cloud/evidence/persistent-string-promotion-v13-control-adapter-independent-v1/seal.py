"""Freeze exact independent source review; no runtime controls or payload reads."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=Path(__file__).parent
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
peer=json.loads((H/'final-review.json').read_bytes())
assert sha(H/'final-review.json')=='c1e01451adce17fd32015bd49792ccc099aef81e5a50cca2188a461d1cb5c745'
assert peer['check_count']==358 and peer['source_review_passed']is True and peer['blocking_findings']==[]
files=dict(peer['checked_files'])
own=['review.py','review.json','attempt01-tool-return.json','INTERIM_REVIEW_STATUS.md','review-v2.py','final-review.json','review-v2-tool-return.json','supersession.json','seal.py']
for n in own:files[str(H/n)]=sha(H/n)
for p,h in files.items():assert sha(Path(p))==h
sizes={p:Path(p).stat().st_size for p in files}
flags={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def save(path,value):
 with path.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(path),'sha256':sha(path)}
review={'path':str(H/'final-review.json'),'sha256':sha(H/'final-review.json')}
manifest=save(H/'manifest.json',{'schema':'promotion_v13_held_control_independent_manifest_v1','canonical_review':review,'files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'total_bytes':sum(sizes.values()),**flags})
freeze=save(H/'freeze.json',{'schema':'promotion_v13_held_control_independent_freeze_v1','manifest':manifest,'review':review,'selected_source':peer['source'],'source_review_passed':True,'superseded_interim_review_is_provenance_only':True,**flags})
with(H/'commit-allowlist.txt').open('x')as f:f.write(''.join(str((H/n).relative_to(R))+'\n'for n in [*own,'manifest.json','freeze.json','commit-allowlist.txt']))
print(json.dumps({'manifest':manifest,'freeze':freeze,'review':review,'file_count':len(files),'total_bytes':sum(sizes.values()),'source_review_passed':True,'actual_control_invoked':False},sort_keys=True))
