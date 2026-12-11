"""Freeze canonical draft05 review and explicit supersession of missed04 cycle."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=Path(__file__).parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
review=json.loads((H/'review.json').read_bytes())
assert sha(H/'review.json')=='6ff0bba47548d7497e36c2fe832820faa224b5fd4341e54bb9de89e8f1f581dd'
assert review['source_review_passed']is True and review['blocking_findings']==[]and review['check_count']==443 and review['late_loop_independent_check_count']==15
own=['record-template-cycle.py','template-cycle-blocker.json','template-cycle-tool-return.json','check-original-late-loop.py','late-loop-checks.json','late-loop-tool-return.json','review.py','review.json','review-tool-return.json','SCOPE.md','seal.py']
files=dict(review['checked_files'])
loop=json.loads((H/'late-loop-checks.json').read_bytes())
for path,h in loop['checked_source_files'].items():
 assert path not in files or files[path]==h;files[path]=h
blocker=json.loads((H/'template-cycle-blocker.json').read_bytes())
for key in ('prior_source','superseded_peer_review','actual_predecessor_template','actual_predecessor_root_review'):
 ref=blocker[key];assert ref['path']not in files or files[ref['path']]==ref['sha256'];files[ref['path']]=ref['sha256']
prior=json.loads(Path(blocker['superseded_peer_review']['path']).read_bytes())
old_harness=str(H.parent/'persistent-string-promotion-v13-boundary-control-independent-v1/review-v2.py')
files[old_harness]=prior['checked_files'][old_harness]
for name in own:files[str(H/name)]=sha(H/name)
for path,h in files.items():assert sha(Path(path))==h
sizes={path:Path(path).stat().st_size for path in files}
flags={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def save(p,value):
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':sha(p)}
ref={'path':str(H/'review.json'),'sha256':sha(H/'review.json')}
manifest=save(H/'manifest.json',{'schema':'promotion_v13_boundary_control_independent_manifest_v2','canonical_review':ref,'files':dict(sorted(files.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(files),'total_bytes':sum(sizes.values()),**flags})
freeze=save(H/'freeze.json',{'schema':'promotion_v13_boundary_control_independent_freeze_v2','review':ref,'manifest':manifest,'selected_source':review['source'],'selected_fragment':review['fragment'],'source_review_passed':True,'supersedes_prior_draft04_clearance':blocker['superseded_peer_review'],**flags})
with(H/'commit-allowlist.txt').open('x')as f:f.write(''.join(str((H/name).relative_to(R))+'\n'for name in [*own,'manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json']))
print(json.dumps({'review':ref,'manifest':manifest,'freeze':freeze,'file_count':len(files),'total_bytes':sum(sizes.values()),'main_checks':443,'separate_late_loop_checks':15,'source_review_passed':True,'actual_control_invoked':False},sort_keys=True))
