"""Seal exact independent capture-packet source review only."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=Path(__file__).parent
raw=(H/'review.json').read_bytes();assert hashlib.sha256(raw).hexdigest()=='bd99777411fe389c0d6d696591572bebb5cc6ed542f1fb8e4e9bb732cef7a2ef'
review=json.loads(raw);assert review['source_review_passed']is True and review['check_count']==397 and review['blocking_findings']==[]
files=dict(review['checked_files'])
for p,h in files.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
owned=['review.py','review.json','review-tool-return.json','SCOPE.md','seal.py']
for name in owned:
 p=H/name;files[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
sizes={p:Path(p).stat().st_size for p in files}
def save(name,value):
 p=H/name
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
m=save('manifest.json',{'schema':'promotion_v13_capture_packet_independent_manifest_v1','files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'source_metadata_bytes':sum(sizes.values()),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
fr=save('freeze.json',{'schema':'promotion_v13_capture_packet_independent_freeze_v1','manifest':m,'review':{'path':str(H/'review.json'),'sha256':hashlib.sha256(raw).hexdigest()},'source_review_passed':True,'operational_sources_placed':False,'operational_consumers_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
with(H/'commit-allowlist.txt').open('x')as f:f.write(''.join(str((H/name).relative_to(R))+'\n'for name in owned+['manifest.json','freeze.json']))
print(json.dumps({'review':{'path':str(H/'review.json'),'sha256':hashlib.sha256(raw).hexdigest()},'manifest':m,'freeze':fr,'files':len(files),'bytes':sum(sizes.values()),'operational_sources_placed':False,'full_port_complete':False},sort_keys=True))
