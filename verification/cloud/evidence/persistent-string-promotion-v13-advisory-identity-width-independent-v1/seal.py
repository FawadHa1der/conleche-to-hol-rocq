"""Seal this finite independent source review; no operational worker invoked."""
import hashlib,json
from pathlib import Path
H=Path(__file__).parent
r=H/'review.json';raw=r.read_bytes();assert hashlib.sha256(raw).hexdigest()=='5a63e5b655bad4287f5dbc45f468d0173edefbcdfd6d3ea2ee6ea204373ca188'
review=json.loads(raw);assert review['source_review_passed']is True and review['blocking_findings']==[]and review['check_count']==222
files=dict(review['checked_files'])
for p,h in files.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
owned=['review.py','review.json','review-tool-return.json','SCOPE.md','seal.py']
for n in owned:
 p=H/n;files[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
sizes={p:Path(p).stat().st_size for p in files}
def save(name,value):
 p=H/name
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
m=save('manifest.json',{'schema':'promotion_v13_advisory_identity_width_independent_manifest_v1','files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'source_metadata_bytes':sum(sizes.values()),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
fr=save('freeze.json',{'schema':'promotion_v13_advisory_identity_width_independent_freeze_v1','manifest':m,'review':{'path':str(r),'sha256':hashlib.sha256(raw).hexdigest()},'source_review_passed':True,'production_main_called':False,'real_payload_stat_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
with(H/'commit-allowlist.txt').open('x')as f:f.write(''.join(str((H/n).relative_to(H.parents[3]))+'\n'for n in owned+['manifest.json','freeze.json']))
print(json.dumps({'review':{'path':str(r),'sha256':hashlib.sha256(raw).hexdigest()},'manifest':m,'freeze':fr,'files':len(files),'bytes':sum(sizes.values()),'production_main_called':False,'full_port_complete':False},sort_keys=True))
