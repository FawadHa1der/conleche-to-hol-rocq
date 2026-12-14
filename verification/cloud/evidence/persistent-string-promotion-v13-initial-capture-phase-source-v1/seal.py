"""Freeze additive initial-capture source analysis and its independent review."""
import argparse,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';O=Path(__file__).parent
p=argparse.ArgumentParser();p.add_argument('--peer-sha',required=True);a=p.parse_args()
assert sys.flags.isolated and sys.dont_write_bytecode
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<=16*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or h==sha
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(name,d):
 q=O/name;b=(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with q.open('xb')as f:f.write(b)
 return {'path':str(q),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
ledger=doc(O/'ledger-v4.json','717c0678f90d4fed68a96f90e01dc1f439de283b608761c489968e5f36d9a4b7')
assert ledger['source_phase_review_passed']is True and ledger['blocking_findings']==[]
for p,h in ledger['checked_files'].items():read(p,h)
peer_path=O/'independent-v1/review.json';peer=doc(peer_path,a.peer_sha)
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():read(p,h)
for n in ['derive.py','derive-v2.py','derive-v3.py','derive-v4.py','ledger.json','ledger-v2.json','ledger-v3.json','ledger-v4.json','derive-v1-tool-return.json','derive-v2-tool-return.json','derive-v3-tool-return.json','derive-v4-tool-return.json','README.md','seal.py']:read(O/n)
return4=doc(O/'derive-v4-tool-return.json');assert return4['exit_code']==0 and return4['chunk_id']=='95fc67'
assert json.loads(return4['output'])['ledger']['sha256']==checked[str(O/'ledger-v4.json')]
review=save('final-review.json',{'schema':'promotion_v13_initial_capture_phase_source_final_v1','selected_ledger':ref(O/'ledger-v4.json'),'independent_source_review':ref(peer_path),'source_projection_review_passed':True,'blocking_findings':[],'provider_sum_bytes':2079121690,'provider_margin_bytes':68361958,'initial_stage_equation':'SC disjoint-union H','later_U_K_R_admission_separate_and_still_pending':True,'streaming_transition_correction_bytes':2097152,'row_journal_serialization_and_context_reserve_explicit':True,'fixed_metadata_outcome_and_failure_encodings_disclosed':True,'all_prior_versions_preserved':True,'hard_python_heap_or_RSS_bound_proved':False,'actual_stage_admission_issued':False,'provider_or_runtime_consumer_called':False,'execution_authorization':False,'final_phase_budget_admitted':False,'proof_acceptance':False,'full_port_complete':False})
read(review['path'],review['sha256'])
manifest=save('manifest.json',{'schema':'promotion_v13_initial_capture_phase_source_manifest_v1','files':dict(sorted(checked.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'offline_source_analysis_only':True,'proof_acceptance':False,'full_port_complete':False})
freeze=save('freeze.json',{'schema':'promotion_v13_initial_capture_phase_source_freeze_v1','final_review':review,'manifest':manifest,'selected_ledger':ref(O/'ledger-v4.json'),'independent_source_review':ref(peer_path),'source_review_passed':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
paths={str(p.relative_to(R))for p in O.iterdir()if p.is_file()};paths.add(str((O/'commit-allowlist.txt').relative_to(R)))
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(paths))+'\n')
print(json.dumps({'final_review':review,'manifest':manifest,'freeze':freeze,'metadata_files':len(checked),'new_top_level_files':len(paths),'full_port_complete':False},sort_keys=True))
