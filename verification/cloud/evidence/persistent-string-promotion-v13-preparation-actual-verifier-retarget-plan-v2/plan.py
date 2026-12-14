"""Finite non-executing retarget plan; no future evidence or verifier is issued."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-v13-preparation-actual-verifier-source-v1';H=E/'persistent-string-promotion-v13-preparation-actual-verifier-retarget-plan-v2';NEW=E/'persistent-string-promotion-v13-preparation-actual-verifier-source-v2'
D10=E/'persistent-string-promotion-boundary-selection-v10-draft';D11=E/'persistent-string-promotion-boundary-selection-v11-draft';P10=E/'persistent-string-promotion-boundary-preparation-source-v9';P11=E/'persistent-string-promotion-boundary-preparation-source-v10';L10=E/'persistent-string-promotion-boundary-preparation-root-launch-v10';L11=E/'persistent-string-promotion-boundary-preparation-root-launch-v11'
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};pins={};checks=[]
SOURCE={'path':str(OLD/'verifier.draft02.py'),'sha256':'fd55952c5cadab0c17c5a2a07a3cb162dbab505f56fca0394684a2e95c28e10d'}
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def ck(v,s):
 if not v:raise AssertionError(s)
 checks.append(s)
def read(p,h):
 p=str(p);ck(p.startswith(str(C)+'/'),'finite source metadata path '+p);b=Path(p).read_bytes();ck(sha(b)==h,'exact source metadata SHA '+p);ck(p not in pins or pins[p]==h,'consistent metadata pin '+p);pins[p]=h;return b
raw=read(SOURCE['path'],SOURCE['sha256']);tree=ast.parse(raw)
manifest=json.loads(read(OLD/'manifest.json','46fb626d3fcfe09de887b34190073f840075f9c44f63a676514cb3f6d876aa0c'))
final=json.loads(read(OLD/'final-review.json','64bc1aaf956631851dbf77ed3343e2248e7e664f2c472f3d10af60d9323b0e66'))
read(OLD/'freeze.json','df817eaa632f2b11319530a3355e18e7cdb5fab28eada5590315b49220448d26')
reader=final['filesystem_reader_contract'];read(reader['path'],reader['sha256'])
ck(final['source']==SOURCE and final['source_review_passed']is True and final['blocking_findings']==[] and final['filesystem_reader_implemented']is False,'selected frozen pure verifier with no filesystem reader')
assigns={n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
fixed=ast.literal_eval(assigns['FIXED'].value);ck(len(fixed)==18,'exact predecessor FIXED18')
generation_path=D11/'capture-packet-generation-v1/source-generation.json';generation=json.loads(read(generation_path,'5ec9fb0c1776e25c201eaa4f0ae91d3080469e67061a6b5ca1a9d20d98cce5e4'))
root_path=C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json';root_hash='be96850c3850a5c91b6bf8fa8e3a14902fa175f8cd78e0134679fde1de6ef5df';root=json.loads(read(root_path,root_hash))
peer_path=D11/'capture-concrete-independent-v1/review.json';peer_hash='71263820c49e48ad42c427a972a4cbe401c437a8336d7e1f37f7d7f3cf7f6132';peer=json.loads(read(peer_path,peer_hash))
ck(root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]and root['independent_source_review']=={'path':str(peer_path),'sha256':peer_hash},'actual current root/peer join')
ck(root['checked_files']==peer['checked_files']and len(peer['checked_files'])==10 and all(type(p)is str and type(h)is str and len(h)==64 for p,h in peer['checked_files'].items()),'actual peer/root exact ten source pins')
ck('proposed_runtime_checked_files'not in peer,'observed current peer uses checked_files only')
outputs=generation['actual_placed_files'];replacements={}
def replace(old,new,sha256,state='actual_existing'):
 ck(old in fixed,'exact predecessor fixed slot '+old);replacements[old]={'old_sha256':fixed[old],'proposed_path':new,'sha256':sha256,'status':state}
for oldpath in fixed:
 if oldpath.startswith(str(P10)+'/'):
  newpath=oldpath.replace(str(P10),str(P11));replace(oldpath,newpath,outputs[newpath]['sha256'])
replace(str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json'),str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json'),outputs[str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json')]['sha256'])
replace(str(D10/'boundary-bindings.draft.json'),str(D11/'boundary-bindings.draft.json'),'77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011')
replace(str(D10/'history-selection.json'),str(D11/'history-selection.json'),'856f935f25a1df8543a539df8fb6598a661847c9a7f25d5e9b51be06ba18caa7')
replace(str(D10/'capture-concrete-independent-v1/review.json'),str(peer_path),peer_hash)
replace(str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json'),str(root_path),root_hash)
replace(str(L10/'confirm-preparation.py'),str(L11/'confirm-preparation.py'),outputs[str(P11/'acceptance/confirm-preparation.candidate.py')]['sha256'],'expected_future_byte_identical_dispatch_copy_not_observed')
replace(str(L10/'issue-request.py'),str(L11/'issue-request.py'),'5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b','author_held_candidate_only_actual_source_and_root_review_pending')
replace(str(C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v1.json'),None,None,'actual_issuer_root_descriptor_pending_root_issuance')
unchanged={p:h for p,h in fixed.items()if p not in replacements};ck(len(unchanged)==5 and len(replacements)==13,'five unchanged and thirteen retargeted fixed slots')
actual={**unchanged,**{v['proposed_path']:v['sha256']for v in replacements.values()if v['status']=='actual_existing'}}
ck(len(actual)==15,'fifteen currently existing fixed leaves; three future obligations remain separate')
for p,h in actual.items():read(p,h)
integers={15714:15721,15715:15722,1879111469:1879160269}
counts={str(k):sum(isinstance(n,ast.Constant)and type(n.value)is int and n.value==k for n in ast.walk(tree))for k in integers}
ck(counts=={'15714':6,'15715':2,'1879111469':6},'exact numeric literal occurrence counts')
key_count=sum(isinstance(n,ast.Constant)and n.value=='proposed_runtime_checked_files'for n in ast.walk(tree));ck(key_count==1,'exact one current peer-map key spelling adaptation')
labels={'complete15714 census':'complete15721 census','journal exact15714 rows':'journal exact15721 rows','complete15715 map adds exact history':'complete15722 map adds exact history'}
for label in labels:ck(sum(isinstance(n,ast.Constant)and n.value==label for n in ast.walk(tree))==1,'exact single human census label '+label)
plan={'schema':'promotion_v13_preparation_actual_verifier_retry_retarget_plan_v1','issuer':'source-planning-agent','source_plan_passed':True,'blocking_findings':[],'predecessor_source':SOURCE,'proposed_new_source_path':str(NEW/'verifier.draft01.py'),'predecessor_failures_and_frozen_records_preserved':True,'current_capture_generation':{'path':str(generation_path),'sha256':pins[str(generation_path)]},'current_capture_root':{'path':str(root_path),'sha256':root_hash},'current_capture_peer':{'path':str(peer_path),'sha256':peer_hash},'unchanged_FIXED_pins':unchanged,'FIXED_retarget_rows':replacements,'fixed_cardinality_remains':18,'actual_existing_fixed_pins':actual,'top_level_path_assignments':{'A':{'old':str(E/'persistent-string-promotion-boundary-preparation-v10'),'new':str(E/'persistent-string-promotion-boundary-preparation-v11')},'L':{'old':str(L10),'new':str(L11)},'H':{'old':str(P10),'new':str(P11)},'S':{'old':str(D10),'new':str(D11)},'D':{'old':str(E/'persistent-string-promotion-boundary-bindings-v10'),'new':str(E/'persistent-string-promotion-boundary-bindings-v10')}},'numeric_literal_replacements':{str(k):v for k,v in integers.items()},'numeric_literal_occurrences':counts,'human_label_replacements':labels,'explicit_peer_schema_key_replacement':{'old':'proposed_runtime_checked_files','new':'checked_files','occurrences':1,'reason':'The actual immutable current peer exposes the same exact ten source pins under checked_files. No fallback or recursive expansion is introduced.'},'unchanged_constraints':{'capture_full11_validator':True,'confirmer_full11_single_stdout_specialization':True,'closed24_root_acceptance':True,'acceptance_domain_formula':'27+q','maximum_q_necessary_not_sufficient_for_launch_directory':26,'launch_directory_independent_child_cap':32,'default_leaf_bytes':16*2**20,'four_observed_size_exception_max_bytes':32*2**20,'physical_inventory_leaf_bytes':256*2**20,'inventory_aggregate_bytes':2*2**30,'exact_inventory_and_two_equal_journal_maps':True,'same_authenticated_inventory_preparation_history_bytes':True,'history_jobs':13,'leaders':704,'controls':68,'genuine_null_session_preserved':True,'root_acceptance_path':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v8.json')},'future_actual_parameter_obligations':{'six_anchor_names':['root_acceptance','capture_collection','capture_outcome','confirmer_collection','issuer_return','quiescence'],'all_six_hashes_pending_actual_retained_artifacts':True,'four_exact_lengths_pending':['input-inventory.json','first-pass.jsonl','second-pass.jsonl','preparation-result.json'],'session_terminal_outcome_history_acceptance_values_not_invented':True},'required_before_source_finalization':['Authenticate actual placed issuer source and its actual root source review; verify root issuer/pass/empty blockers/no authority and exact source/independent-peer joins.','Require actual issuer source digest to match the reviewed held candidate, or preserve this plan and create a fresh explicit revised plan.','Construct a fresh v2 module by finite AST-position literal edits only, including exact current peer key. Prove all other AST and nonliteral bytes unchanged.','Keep dispatched-confirmer path as a required future identical-copy condition; do not claim the file exists or execute it.','Review finite metadata-domain helpers and unchanged limits without executing full verify or inventing actual anchors.'],'filesystem_reader_implemented':False,'filesystem_reader_limitation':'A separately reviewed bounded identity-preserving reader remains required before actual retained-metadata verification. This retarget adds no reader, stat census, physical payload read or operational authority.','source_finalization_pending_actual_issuer_root':True,'verifier_source_created':False,'verifier_or_consumer_or_reader_executed':False,'future_paths_probed':False,'checked_source_metadata':dict(sorted(pins.items())),'check_count':len(checks),'checks':checks,**F}
b=enc(plan)
with(H/'plan.json').open('xb')as f:f.write(b)
print(json.dumps({'plan_sha256':sha(b),'checks':len(checks),'metadata_pins':len(pins),'current_fixed_pins':len(actual),'unresolved_or_expected_future_fixed_slots':3,'source_finalized':False,**F},sort_keys=True))
