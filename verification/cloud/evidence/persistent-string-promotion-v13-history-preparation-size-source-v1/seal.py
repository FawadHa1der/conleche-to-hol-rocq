import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=Path(__file__).parent
def raw(p):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=32*2**20;return b
def sha(p):return hashlib.sha256(raw(p)).hexdigest()
def doc(p,h=None):
 b=raw(p);assert h is None or hashlib.sha256(b).hexdigest()==h;return json.loads(b)
def save(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
history=doc(D/'history-projection.json','0f5c4e0c89ce6a7bcbc2396ee2893ac7a90d8a75d7ffe88abe1e7b94573b9611')
size=doc(D/'preparation-size-envelope.json','7deafb8e50d8f4a4bd8ab7e6bf3aefbff86bf192dd8b3dd5932931f9e93a9376')
peer_path=D/'summary-shape-review-v1/review.json';peer=doc(peer_path,'8b53dbb123f08ad22453cec4673234ddeae3b12a89d1c9be20329e25963f8664')
disjoint_path=D/'addition-disjointness-v1/review.json';disjoint=doc(disjoint_path,'b1492db6de82a575c38f45c626986375eee20c95413dd788f1fc8a014d903c03')
assert peer['source_shape_review_passed']is True and peer['blocking_findings']==[]and peer['check_count']==59
assert disjoint['source_map_disjointness_passed']is True and disjoint['blocking_findings']==[]and disjoint['check_count']==27
assert size['preparation_result_bytes_lower']==size['preparation_result_bytes_upper']==peer['complete_preparation_source_projected_bytes']==3243304
assert size['budget_after_previously_counted_five_capture_metadata_files']['remaining_before_K_R_and_all_other_required_U']==7565215
for record in (history,size,peer,disjoint):assert record['proof_acceptance']is record['full_port_complete']is record['final_phase_budget_admitted']is False
files={}
for report,key in ((history,'checked_source_and_metadata'),(size,'checked_source_and_metadata'),(peer,'checked_files'),(disjoint,'checked_files')):
 for p,h in report[key].items():assert sha(p)==h and(p not in files or files[p]==h);files[p]=h
own=['derive-history.py','history-projection.json','history-tool-return.json','size-preparation.py','preparation-size-envelope.json','preparation-size-tool-return.json','README.md','seal.py']
for name in own:files[str(D/name)]=sha(D/name)
for sub,h in [('summary-shape-review-v1','56e3861884d444911717e55ece8b579501c8ec4a0c7db4070f60913be2b0f973'),('addition-disjointness-v1','fda53d4bb5aec9ecc20ca79c5860dd689f0d7f2a831ac294709f11b8d270f453')]:
 manifest=doc(D/sub/'manifest.json',h)
 for p,digest in manifest['files'].items():assert sha(p)==digest
 for rel in (D/sub/'commit-allowlist.txt').read_text().splitlines():
  p=R/rel;assert p.is_relative_to(D/sub);files[str(p)]=sha(p)
final={'schema':'promotion_v13_history_preparation_size_source_final_v1','source_projection_review_passed':True,'blocking_findings':[],'author':'/root/phase_admission','independent_shape_review':{'path':str(peer_path),'sha256':sha(peer_path)},'independent_source_map_disjointness_review':{'path':str(disjoint_path),'sha256':sha(disjoint_path)},
 'history_prediction_bytes':142293,'history_prediction_sha256':'d49bd82e5b68c42465406bb6c706b7f362910cbef940a72030070ba963798caa','conditional_preparation_result_bytes_lower':3243304,'conditional_preparation_result_bytes_upper':3243304,'remaining_necessary_provider_allowance_before_all_other_U_K_R':7565215,
 'condition':'Exact successful source shape and summary contract for current SC+H; five capture metadata files retain the previously observed width assumption. No actual result or summary is asserted.',
 'modeled_operational_artifacts_written':False,'provider_prepare_or_actual_consumer_called':False,'all_other_U_K_R_counted':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'final-review.json',final);files[str(D/'final-review.json')]=sha(D/'final-review.json')
manifest={'schema':'promotion_v13_history_preparation_size_source_manifest_v1','files':dict(sorted(files.items())),'file_count':len(files),'source_metadata_bytes':sum(len(raw(p))for p in files),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'manifest.json',manifest)
freeze={'schema':'promotion_v13_history_preparation_size_source_freeze_v1','manifest':{'path':str(D/'manifest.json'),'sha256':sha(D/'manifest.json')},'final_review':{'path':str(D/'final-review.json'),'sha256':sha(D/'final-review.json')},'source_projection_review_passed':True,'actual_history_or_preparation_issued':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'freeze.json',freeze)
allow={str(Path(p).relative_to(R))for p in files if Path(p).is_relative_to(D)}
allow.update(str((D/n).relative_to(R))for n in ['manifest.json','freeze.json','seal-tool-return.json','commit-allowlist.txt'])
with (D/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(allow))+'\n')
print(json.dumps({'final_review_sha256':sha(D/'final-review.json'),'manifest_sha256':sha(D/'manifest.json'),'freeze_sha256':sha(D/'freeze.json'),'checked_source_metadata_files':len(files),'commit_files':len(allow),'commit_allowlist_sha256':sha(D/'commit-allowlist.txt'),'actual_H_or_preparation_written':False,'full_port_complete':False},sort_keys=True))
