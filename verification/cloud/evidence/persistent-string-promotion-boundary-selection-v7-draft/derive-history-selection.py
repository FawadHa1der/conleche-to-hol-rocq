"""Exact selected historical vectors for future acceptance; metadata only."""
import hashlib,json
from pathlib import Path
H=Path(__file__).parent;E=H.parent;checked={}
def doc(p,sha):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==sha;checked[str(p)]=sha;return json.loads(b)
binding=doc(H/'boundary-bindings.draft.json','e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683')
prior=doc(E/'persistent-string-promotion-boundary-selection-v6/history-selection.json','2c49fba2379ecb0fddd16b1152cf7fb6d1b7626cc3b2abba4828363780a7df71')
support_path=E/'persistent-string-promotion-post-history-root-v11/post-disposition-history.json'
support=doc(support_path,'4e6cd61db5f20523650cd5b5767f45b440bc6f483e7b397689e970b65678821f')
delta_path=E/'persistent-string-promotion-generation5-preservation-post-history-v1/attempt02/history.json'
delta=doc(delta_path,'d1ca965c059e4300efaf435035980b5397fcf1c94dc03f9aa28af033a23fc891')
assert len(prior['leaders'])==351 and len(prior['control_pids'])==33
assert binding['post_disposition_jobs']==support['jobs']and binding['post_disposition_jobs'][:5]==prior['jobs']
leaders=list(prior['leaders']);new_receipts=[]
for job in support['jobs'][-2:]:
 assert job['session_id']in(73700,64642)and job['actual_command_count']==len(job['receipt_refs'])
 for ref in job['receipt_refs']:
  p=Path(ref['path']);r=doc(p,ref['sha256']);assert r['leader']['ppid']in job['control_pids']
  assert r['proof_acceptance']is False and r['full_port_complete']is False
  leaders.append(r['leader']);new_receipts.append(ref)
assert len(new_receipts)==116 and len(leaders)==467 and leaders==delta['leaders']
assert len({r['pid']for r in leaders})==len({r['pgrp']for r in leaders})==467
controls=sorted(set(prior['control_pids'])|{pid for job in support['jobs'][-2:]for pid in job['control_pids']})
assert len(controls)==42 and controls==support['all_known_control_pids']==binding['all_known_control_pids']==delta['required_absent_pids']
sessions=sorted(set(prior['post_disposition_sessions'])|{73700,64642})
assert sessions==[35992,46479,64642,72360,73700,87689]
assert support['jobs'][3]['session_id']is None
d={'schema':'persistent_string_promotion_v7_actual_history_metadata_selection_v1','binding':{'path':str(H/'boundary-bindings.draft.json'),'sha256':checked[str(H/'boundary-bindings.draft.json')]},'jobs':binding['post_disposition_jobs'],'leader_count':467,'leaders':leaders,'control_count':42,'control_pids':controls,'post_disposition_sessions':sessions,'null_session_retained':True,'root_issued_history_support':{'path':str(support_path),'sha256':checked[str(support_path)]},'post_archive_leader_delta':{'path':str(delta_path),'sha256':checked[str(delta_path)]},'new_command_receipt_metadata_hashed':116,'prior_selected_leader_vector_preserved':True,'checked_metadata_files':checked,'future_prepared_history_same_hash_as_root_support_claimed':False,'current_process_absence_observed':False,'actual_prepare_executed':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'history-selection.json';p.open('x').write(json.dumps(d,indent=2,sort_keys=True)+'\n');print(json.dumps({'history_selection':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'leaders':467,'controls':42,'post_disposition_sessions':sessions,'new_receipts':116,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
