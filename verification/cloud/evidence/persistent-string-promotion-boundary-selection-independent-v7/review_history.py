"""Independent selected-history companion review; finite JSON metadata only."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'persistent-string-promotion-boundary-selection-v7-draft';H=Path(__file__).parent;checked={}
def doc(p,h):
 p=Path(p);assert p.suffix=='.json';b=p.read_bytes();assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h;checked[str(p)]=h;return json.loads(b)
binding=doc(A/'boundary-bindings.draft.json','e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683')
selected=doc(A/'history-selection.json','5accba5115bb6312887c6cb6abee330909a296904d0561561f63b3c2f24abf8a')
prior=doc(E/'persistent-string-promotion-boundary-selection-v6/history-selection.json','2c49fba2379ecb0fddd16b1152cf7fb6d1b7626cc3b2abba4828363780a7df71')
support=doc(E/'persistent-string-promotion-post-history-root-v11/post-disposition-history.json','4e6cd61db5f20523650cd5b5767f45b440bc6f483e7b397689e970b65678821f')
delta=doc(E/'persistent-string-promotion-generation5-preservation-post-history-v1/attempt02/history.json','d1ca965c059e4300efaf435035980b5397fcf1c94dc03f9aa28af033a23fc891')
assert selected['jobs']==support['jobs']==binding['post_disposition_jobs']and selected['jobs'][:5]==prior['jobs']and len(selected['jobs'])==7
assert [j['session_id']for j in selected['jobs']]==[72360,87689,35992,None,46479,73700,64642]
leaders=list(prior['leaders']);assert len(leaders)==351
count=0
for job in selected['jobs'][-2:]:
 assert job['actual_command_count']==len(job['receipt_refs'])
 for ref in job['receipt_refs']:
  receipt=doc(ref['path'],ref['sha256']);leaders.append(receipt['leader']);count+=1
  assert receipt['leader']['ppid']in job['control_pids']and receipt['proof_acceptance']is False and receipt['full_port_complete']is False
assert count==selected['new_command_receipt_metadata_hashed']==116
assert leaders==selected['leaders']==delta['leaders']and len(leaders)==len({r['pid']for r in leaders})==len({r['pgrp']for r in leaders})==selected['leader_count']==467
controls=sorted(set(prior['control_pids'])|set(selected['jobs'][-2]['control_pids'])|set(selected['jobs'][-1]['control_pids']))
assert controls==selected['control_pids']==support['all_known_control_pids']==binding['all_known_control_pids']==delta['required_absent_pids']and len(controls)==selected['control_count']==42
sessions=sorted(set(prior['post_disposition_sessions'])|{73700,64642})
assert selected['post_disposition_sessions']==sessions==[35992,46479,64642,72360,73700,87689]and selected['null_session_retained']is True
assert selected['binding']=={'path':str(A/'boundary-bindings.draft.json'),'sha256':checked[str(A/'boundary-bindings.draft.json')]}
assert selected['prior_selected_leader_vector_preserved']is True and selected['future_prepared_history_same_hash_as_root_support_claimed']is False
assert all(selected[k]is False for k in ('current_process_absence_observed','actual_prepare_executed','proof_acceptance','full_port_complete'))
assert len(selected['checked_metadata_files'])==120 and all(checked.get(p)==h for p,h in selected['checked_metadata_files'].items())
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
review={'schema':'persistent_string_promotion_selection_v7_independent_history_companion_review_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'metadata_review_passed':True,'blocking_findings':[],'checked_files':checked,'history_selection':{'path':str(A/'history-selection.json'),'sha256':checked[str(A/'history-selection.json')]},'exact_old_leaders_preserved':351,'new_receipt_metadata_hashed':116,'complete_leaders':467,'complete_controls':42,'complete_jobs':7,'post_disposition_sessions':sessions,'genuine_null_session_retained':True,'actual_prepare_executed':False,'fresh_current_absence_observed':False,'payload_bytes_hashed':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'history-companion-review.json';b=(json.dumps(review,indent=2,sort_keys=True)+'\n').encode();p.open('xb').write(b)
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(b).hexdigest(),'files':len(checked),'leaders':467,'controls':42,'full_port_complete':False}))
