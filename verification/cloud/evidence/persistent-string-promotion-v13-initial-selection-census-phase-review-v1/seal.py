import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=Path(__file__).parent
def raw(p):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=32*2**20;return b
def sha(p):return hashlib.sha256(raw(p)).hexdigest()
def doc(p,h):
 b=raw(p);assert hashlib.sha256(b).hexdigest()==h;return json.loads(b)
def save(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
review=doc(D/'review.json','73201007c7040865c95fdae01572f873d453625732dad3f4f84ea766ea6f582f')
peer_path=D/'serializer-independent-v1/review.json'
peer=doc(peer_path,'cd36fe6f8abddd9318c6bd18d6901ceb07b049400ec875520187593be16f9475')
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['check_count']==274
root_path=C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v1.json'
root=doc(root_path,'66f06d30745297cb98a37c43d60b842473e04daa9e435e79f71aebe197c0e2d1')
assert root['source_observation_checked']is True and root['runtime_admission']is False and root['input_count']==15714 and root['physical_bytes_stat_only']==1879111469
assert root['declaration']==review['selected_declaration']and root['stat_census']==review['advisory_stat_census']
for record in (root,peer,review):assert record['proof_acceptance']is record['full_port_complete']is False
summary={'schema':'promotion_v13_initial_census_and_conditional_serializer_independent_final_v1','reviewer':'/root/phase_admission','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_advisory_census_and_conditional_serializer_review_passed':True,'blocking_findings':[],'census_review':{'path':str(D/'review.json'),'sha256':sha(D/'review.json')},'independent_serializer_source_review':{'path':str(peer_path),'sha256':sha(peer_path)},'root_source_observation':{'path':str(root_path),'sha256':sha(root_path)},'advisory_count':15714,'advisory_physical_bytes':1879111469,'initial_necessary_provider_margin_before_H_and_later_controls':68504251,'conditional_five_capture_metadata_bytes':{'minimum_width':49629200,'twenty_digit_width':76728417},'conditional_provider_margin_after_only_those_five_files':{'minimum_width':18875051,'twenty_digit_width':-8224166},'same_initial_path_set_boundary_shape_bytes':{'minimum_width':70257834,'twenty_digit_width':121894422},'source_identity_width_pass_recommended':True,'reason':'The coarse20-digit encoding model does not fit the later provider allowance even before remaining additions; the minimum model leaves space. Neither proves actual feasibility or impossibility. Exact current identity widths and the complete required later map remain to be observed and reviewed.','actual_selected_payload_contents_read':False,'actual_identity_or_absence_accepted':False,'complete_later_U_K_R_counted':False,'final_phase_budget_admitted':False,'whole_heap_or_RSS_bound_proved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'final-review.json',summary)
own=['assess.py','tool-return.json','review.json','seal.py','final-review.json']
files={str(D/name):sha(D/name)for name in own}
for p,h in review['checked_source_and_metadata'].items():assert sha(p)==h;files[p]=h
for p,h in peer['checked_files'].items():assert sha(p)==h;files[p]=h
files[str(root_path)]=sha(root_path)
for rel in (D/'serializer-independent-v1/commit-allowlist.txt').read_text().splitlines():
 p=R/rel;assert p.is_relative_to(D/'serializer-independent-v1');files[str(p)]=sha(p)
manifest={'schema':'promotion_v13_initial_census_phase_manifest_v1','files':dict(sorted(files.items())),'file_count':len(files),'aggregate_source_metadata_bytes':sum(len(raw(p))for p in files),'actual_payload_or_provider_operation':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'manifest.json',manifest)
freeze={'schema':'promotion_v13_initial_census_phase_freeze_v1','manifest':{'path':str(D/'manifest.json'),'sha256':sha(D/'manifest.json')},'final_review':{'path':str(D/'final-review.json'),'sha256':sha(D/'final-review.json')},'source_metadata_review_passed':True,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(D/'freeze.json',freeze)
commit={str(Path(p).relative_to(R))for p in files if Path(p).is_relative_to(D)}
commit.update(str((D/name).relative_to(R))for name in ['manifest.json','freeze.json','seal-tool-return.json','commit-allowlist.txt'])
with (D/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(commit))+'\n')
print(json.dumps({'final_review_sha256':sha(D/'final-review.json'),'manifest_sha256':sha(D/'manifest.json'),'freeze_sha256':sha(D/'freeze.json'),'checked_source_metadata_files':len(files),'commit_files':len(commit),'commit_allowlist_sha256':sha(D/'commit-allowlist.txt'),'final_phase_admitted':False,'full_port_complete':False},sort_keys=True))
