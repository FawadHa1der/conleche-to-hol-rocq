"""Seal completed source-only review; no verifier or reader invocation."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';O=Path(__file__).parent;I=O/'independent-v1';P=E/'persistent-string-promotion-v13-preparation-actual-verifier-retarget-plan-v2';pins={}
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'filesystem_reader_implemented':False,'full_actual_verification_attempted':False,'actual_request_or_acceptance_issued':False,'runtime_admission':False}
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return (json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 p=str(p);b=Path(p).read_bytes();d=sha(b);assert h is None or d==h,(p,h,d);assert p not in pins or pins[p]==d;pins[p]=d;return b
def write(p,b):
 with p.open('xb')as f:f.write(b)
source=O/'verifier.draft01.py';raw=read(source,'7026722e6c47ad1639bd3d84c267680e97f88fec19c237502f6a88addafa9a97');assert len(raw)==30349
con=json.loads(read(O/'conservation.json','d6d99159ae596920b4092a39cba3db109234ebebdbf12e1130ac9ac519b8178b'))
assert con['literal_edit_count']==54 and con['check_count']==79 and con['all_other_source_bytes_unchanged']is True and con['exact_AST_delta_only']is True
for p,h in con['checked_source_metadata'].items():read(p,h)
peer=json.loads(read(I/'review.json','9faafc312e01c3599a3d30ca889fe23925865c683e2b0fa6e81354ad601413c6'))
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['check_count']==349 and peer['semantic_rejection_count']==92 and peer['exact_literal_change_count']==54 and peer['all_other_AST_and_source_bytes_unchanged']is True and peer['fixed_pin_count']==18
assert peer['selected_source']['path']==str(source)and peer['selected_source']['sha256']==sha(raw)
assert peer['verify_call_count']==0 and type(peer['pure_helper_guard_violations'])is int and peer['pure_helper_guard_violations']==0
for k in F:assert peer[k]is False,k
for p,v in peer['observed_offline_source_metadata'].items():assert len(read(p,v['sha256']))==v['bytes']
pm=json.loads(read(P/'manifest.json','a70c63b33641269771a28a8cd7c4060c83900c689be9f70444eeadecd8c3799a'));read(P/'freeze.json','d4e8b1792b6c556a7774e87319d8cbac4e9b1b72444c37502eb7651486550ac8')
for p,h in pm['offline_checked_files'].items():read(p,h)
ip=json.loads((O/'independent-seal-parameters.json').read_text())
im=json.loads(read(I/'manifest.json',ip['manifest_sha256']));read(I/'freeze.json',ip['freeze_sha256'])
for p,v in im['analysis_files'].items():assert len(read(p,v['sha256']))==v['bytes']
own=['author.py','verifier.draft01.py','conservation.json','author-tool-return.json','failed-inspection-tool-return.json','inspection-tool-return.json','INSPECTION_FAILURE.md','CONTRACT.md','seal.py','seal-v2.py','failed-seal-tool-return.json','SEAL_FAILURE.md','independent-seal-parameters.json']
child=['independent-v1/'+p for p in ip['files']]
review={'schema':'promotion_v13_retry_actual_metadata_verifier_final_source_review_v1','source':con['source'],'baseline_source':con['old_source'],'source_review_passed':True,'blocking_findings':[],'independent_source_review':{'path':str(I/'review.json'),'sha256':pins[str(I/'review.json')]},'author_source_checks':79,'independent_source_checks':349,'independent_semantic_rejections':92,'exact_literal_changes':54,'all_other_AST_and_source_bytes_unchanged':True,'fixed_source_metadata_pins':18,'unchanged_fixed_pairs':5,'retargeted_fixed_pairs':13,'future_actual_parameters_required':{'anchor_names':['root_acceptance','capture_collection','capture_outcome','confirmer_collection','issuer_return','quiescence'],'observed_length_count':4,'no_values_invented':True},'full11_closed24_inventory_journal_history_bounds_conserved':True,'historical_plans_failures_and_frozen_sources_unchanged':True,'source_module_has_no_actual_main_dispatch':True,'reader_contract':{'path':str(E/'persistent-string-promotion-v13-preparation-actual-verifier-source-v1/READER_CONTRACT.md'),'sha256':'68ce8404910647e528bf1d07e40b147ba452f1e4157ac21bbb645cb7ad34e8cd'},'reader_requirement':'A separately reviewed bounded identity-preserving finite metadata reader or root-authenticated immutable inputs remain required before actual review; no such reader is supplied here.','offline_audit_only':True,**F}
write(O/'final-review.json',enc(review));own.append('final-review.json')
allow=sorted(own+child+['manifest.json','freeze.json','commit-allowlist.txt','seal-tool-return.json'])
write(O/'commit-allowlist.txt',('\n'.join(str((O/p).relative_to(R))for p in allow)+'\n').encode())
for p in own+child+['commit-allowlist.txt']:read(O/p)
m={'schema':'promotion_v13_retry_actual_metadata_verifier_source_manifest_v1','source':con['source'],'final_source_review':{'path':str(O/'final-review.json'),'sha256':pins[str(O/'final-review.json')]},'source_review_passed':True,'blocking_findings':[],'offline_checked_files':dict(sorted(pins.items())),'offline_pin_count':len(pins),'own_packet_allowlist':[str((O/p).relative_to(R))for p in allow],'offline_audit_only':True,**F};b=enc(m);write(O/'manifest.json',b)
f={'schema':'promotion_v13_retry_actual_metadata_verifier_source_freeze_v1','manifest':{'path':str(O/'manifest.json'),'sha256':sha(b)},'source':con['source'],'source_review_passed':True,'offline_audit_only':True,**F};z=enc(f);write(O/'freeze.json',z)
print(json.dumps({'source_sha256':sha(raw),'final_review_sha256':pins[str(O/'final-review.json')],'manifest_sha256':sha(b),'freeze_sha256':sha(z),'offline_pins':len(pins),'allowlist_paths':len(allow),**F},sort_keys=True))
