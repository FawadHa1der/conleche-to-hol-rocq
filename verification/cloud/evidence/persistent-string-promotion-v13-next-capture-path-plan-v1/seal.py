"""Seal the reviewed source-only retry path plan; no operational target writes."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';O=Path(__file__).parent.resolve();checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<=16*2**20;sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h;(checked.setdefault(str(p),sha)==sha)or(_ for _ in()).throw(AssertionError('conflict'));sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(name,value):
 b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();p=O/name
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
plan=doc(O/'path-plan.json','750cdd94e78659ca65879b6670691369e26ad991d4ee2a1d74f4d749fb7fb7f8');assert plan['old_selection_exactly_reconstructed']is True
for p,h in plan['checked_source_metadata'].items():read(p,h)
peers=[(O/'destination-independent-v1/analysis.json','a2fe67ec0179bbc34766ec0a5d88981b81bc3939d3e14157a28430ae07455cb0','source_analysis_passed',74),(O/'selection-plan-independent-v1/review-v2.json','125ffc4bee3463b9ada826256ae2b12c63e5bb28fb5a3dbf1362b15db070cbdc','source_plan_review_passed',212)]
for p,h,field,count in peers:
 j=doc(p,h);assert j[field]is True and j['check_count']==count and j['proof_acceptance']is j['full_port_complete']is False
for directory,h in [(O/'destination-independent-v1','b2a8bb90844b99c6b7a3cd32c4c7a4c7410053861eb6ba93ff5cb1ba4e60ad9d'),(O/'selection-plan-independent-v1','85888326f5092d982bb0606000892f349123952c06885937c233cc9db3c8bbcd')]:
 for p,sha in doc(directory/'manifest.json',h)['files'].items():read(p,sha)
for directory in [O,O/'destination-independent-v1',O/'selection-plan-independent-v1']:
 for p in sorted(directory.iterdir()):
  if p.is_dir():assert p in [O/'destination-independent-v1',O/'selection-plan-independent-v1'];continue
  read(p)
review=save('final-review.json',{'schema':'promotion_v13_next_capture_path_plan_final_source_review_v1','plan':ref(O/'path-plan.json'),'independent_destination_review':ref(peers[0][0]),'independent_selection_plan_review':ref(peers[1][0]),'destination_checks':74,'selection_checks':212,'old_selected_paths_preserved':15714,'required_additional_freeze_bytes':937,'new_static_control_sizes_not_yet_known':True,'keep_absent_destination_v10':True,'new_capture_paths_require_fresh_proposal_and_source_reviews':True,'source_plan_review_passed':True,'blocking_findings':[],'remaining_before_runtime':['complete direct-reader closure audit','new immutable template/proposal/planner/driver/binder/capture/control adapters and reviews','new stat census/binding/phase admission/quiescence'],'actual_new_source_generation_executed':False,'operational_targets_written':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False});read(review['path'],review['sha256'])
manifest=save('manifest.json',{'schema':'promotion_v13_next_capture_path_plan_source_manifest_v1','files':dict(sorted(checked.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'source_metadata_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save('freeze.json',{'schema':'promotion_v13_next_capture_path_plan_source_freeze_v1','manifest':manifest,'final_review':review,'source_plan_review_passed':True,'operational_targets_written':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
paths={str(Path(p).relative_to(R))for p in checked if Path(p).is_relative_to(O)}|{str(Path(v['path']).relative_to(R))for v in [manifest,freeze]}|{str((O/'commit-allowlist.txt').relative_to(R))}
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(paths))+'\n')
print(json.dumps({'final_review':review,'manifest':manifest,'freeze':freeze,'source_metadata_files':len(checked),'finite_commit_paths':len(paths),'full_port_complete':False},sort_keys=True))
