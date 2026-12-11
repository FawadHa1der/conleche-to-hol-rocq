"""Checkpoint reviewed source-only selection and actual advisory stat observation."""
import datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()and p.is_file()
 b=p.read_bytes();assert len(b)<=32*2**20
 d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h)
 assert str(p)not in checked or checked[str(p)]==d
 checked[str(p)]=d;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def write(p,d):
 with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
records=[
 (C/'persistent-string-promotion-v13-selection-resolution-root-source-review-v1.json','c14fdee101bbd6cf2e77311458b288ef67370fa056a12a2cd738586b67899678','source_review_passed'),
 (C/'persistent-string-promotion-v13-control-adapter-root-source-review-v1.json','fe225fd04e2aca219b1ab996977d5c70f2650ccc602f924aa4da2925857d29e6','source_review_passed'),
 (C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v1.json','66f06d30745297cb98a37c43d60b842473e04daa9e435e79f71aebe197c0e2d1','source_observation_checked'),
 (E/'persistent-string-promotion-v13-selection-phase-admission-source-v1/review.json','591444150621a901bc993a7036ac8b1c4481e69eba226c659b199187ec524cd4','source_review_passed')
]
for p,h,pass_field in records:
 d=doc(p,h);assert d[pass_field]is True and d['blocking_findings']==[]
 assert d['proof_acceptance']is d['full_port_complete']is False
 for q,sha in d['checked_files'].items():read(q,sha)
for p,h in [
 (D/'selection-resolution-independent-v1/manifest.json','6206ece59ae5aaef8d10f642415d7a1c21ad1ba91ebfcf4ee71e87f7180d96d8'),
 (E/'persistent-string-promotion-v13-selection-phase-admission-source-v1/manifest.json','2323d87d66f4c7f6528043b8c66de91075626c9a2567fe625393a339f30a7ea1')]:
 d=doc(p,h)
 for q,sha in d['files'].items():read(q,sha)
lists=[
 D/'selection-resolution-source-v1/commit-allowlist.txt',
 D/'selection-resolution-independent-v1/commit-allowlist.txt',
 E/'persistent-string-promotion-v13-selection-phase-admission-source-v1/commit-allowlist.txt',
 E/'persistent-string-promotion-v13-control-adapter-source-v1/commit-allowlist-v2.txt',
 E/'persistent-string-promotion-v13-control-adapter-independent-v1/commit-allowlist.txt'
]
for p in lists:
 for relative in read(p).decode().splitlines():
  q=R/relative;assert str(q.relative_to(R))==relative;read(q)
for directory in (D/'selection-resolution-root-v1',D/'source-resolution-observation-v1',E/'persistent-string-promotion-v13-control-adapter-root-v1'):
 for p in sorted(directory.iterdir()):
  assert p.is_file()and not p.is_symlink();read(p)
obs=doc(records[2][0],records[2][1])
assert obs['input_count']==15714 and obs['physical_bytes_stat_only']==1879111469 and obs['runtime_admission']is False
read(Path(__file__))
inventory=write(O/'inventory.json',{'schema':'promotion_v13_source_selection_checkpoint_inventory_v1','files':dict(sorted(checked.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'source_and_metadata_only':True,'proof_acceptance':False,'full_port_complete':False})
record={'schema':'promotion_v13_source_selection_root_checkpoint_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'inventory':inventory,'review_records':[ref(p)for p,h,f in records],'source_metadata_files_rehashed':len(checked),'source_metadata_bytes_rehashed':sum(sizes.values()),'actual_source_stat_observation':ref(records[2][0]),'initial_input_count':15714,'physical_bytes_stat_only':1879111469,'necessary_provider_margin_before_history_and_later_controls':68504251,'driver_independent_checks':444,'request_control_independent_checks':358,'role_contract_independent_checks':128,'source_only_phase_ledger_preserved':True,'serializer_source_author_checks_only_at_this_checkpoint':True,'generated_binding_or_history_issued':False,'all_later_controls_selected':False,'complete_final_phase_budget_admitted':False,'actual_payload_capture_or_scan_started':False,'new_compiler_or_kernel_acceptance':False,'proof_acceptance':False,'full_port_complete':False}
checkpoint=write(C/'persistent-string-promotion-v13-source-selection-root-checkpoint-v1.json',record)
allow=sorted({str(Path(p).relative_to(R))for p in checked}|{str(Path(inventory['path']).relative_to(R)),str(Path(checkpoint['path']).relative_to(R))})
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(allow)+'\n')
print(json.dumps({'checkpoint':checkpoint,'source_metadata_files':len(checked),'source_metadata_bytes':sum(sizes.values()),'finite_commit_paths':len(allow),'full_port_complete':False},sort_keys=True))
