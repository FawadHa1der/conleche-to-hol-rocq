"""Resolve source-only archive parameters from exact immutable metadata anchors."""
import hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;P=E/'persistent-string-promotion-generation7-failure-independent-v1'
def ref(p,h=None):
 p=Path(p);a=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=16*2**20;b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d;return{'path':str(p),'sha256':d}
def doc(r):ref(r['path'],r['sha256']);return json.loads(Path(r['path']).read_bytes())
assert len(sys.argv)==3
history_ref=ref(Path(sys.argv[1]),sys.argv[2]);history=doc(history_ref)
assert len(history['prior_leaders'])==585 and len(history['prior_controls'])==59 and len(history['new_leaders'])==118 and len(history['leaders'])==703 and len(history['required_absent_pids'])==64
assert history['new_controls']==[166343,166345,166346,166347,166363]and history['actual_tool_chunks']==['9c7cf9','945b4f','9a35e0','e98a5f','d92acb']
assert history['proof_acceptance']is history['full_port_complete']is False
peer_ref=ref(P/'results.json','2f7634278e57a6fe14ba97cd7bd184f6cb697cf064593db9389f8afa48d05603');peer=doc(peer_ref)
root_ref=ref(C/'persistent-string-promotion-v7-failure-root-metadata-disposition-v1.json','e7b5515cdc1ea5c249836999ed8c10b3c02cf55eefa6d3b31980f94989ba9834');root=doc(root_ref)
assert root['actual_tool_session']==48634 and root['command_receipt_count']==118 and root['stop_action']is None and root['whole_failed_generation_archived']is root['proof_acceptance']is root['full_port_complete']is False
extra=[ref(C/'persistent-string-promotion-generation7-failure-independent-review-v1.json','f7f0fe0404ebd40c268cefed138dbf2ea5d893238c0b69e93a3e32f0a5c5d9a5'),ref(C/'persistent-string-promotion-generation7-root-terminal-disposition-v1.json','8a3058e8836900ae38e94500b8e66c97058e15ef4be3e1ef35ab4948a8baaa83')]
for folder in[E/'persistent-string-promotion-v7-failure-root-metadata-v1',E/'persistent-string-promotion-generation7-terminal-root-v1']:
 paths=sorted(p for p in folder.iterdir()if p.is_file());assert len(paths)<=32
 extra.extend(ref(p)for p in paths)
# Published peer metadata is immutable; include complete source/metadata packet
# without recursively dereferencing any native declaration inside it.
for n in('manifest.json','freeze.json','review-tool-return.json'):
 extra.append(ref(P/n))
params={'schema':'persistent_string_promotion_generation7_preservation_source_parameters_v1','source_only':True,'ready':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'scope':'Resolved retained metadata/source inputs only. No native payload map dereferenced or actual preservation/absence authorized.','derive_source':ref(H/'derive-source-v2.py','cd6d7e2f8f289dcf6305d61d194d9297fb44ab9083227ac64df0a97642873904'),'actual_failed_guard_collection':ref(E/'persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json','643ff19e23a3d5dbabba2bb15e5cba1459640848de09fa627b0acbc22be7968c'),'guard_command_template':ref(E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42'),'root_failure_disposition':root_ref,'failure_peer_results':peer_ref,'declared_command_metadata':peer['receipt_metadata'],'marker_metadata':peer['marker_copy_metadata'],'generation_census':peer['generation_stat_census'],'complete_history':history_ref,'prior_history':ref(E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json','a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab'),'actual_tool_session':48634,'actual_tool_chunks':history['actual_tool_chunks'],'actual_raw_command_exit':1,'actual_command_elapsed_seconds':peer['failure_elapsed_seconds'],'actual_stop_action_field_present':False,'failed_receipt_declared':peer['failed_receipt'],'failed_result_declared':peer['failed_result'],'failure_summary':'compile693 AguaLArenaNameStringPromotionPreparation.v: syntax error at retained line121; command exit1, no supervised stop action','future_archive_destination':str(E/'persistent-string-promotion-failure-v7'),'future_job_evidence_root':'/workspace/.proof-native/persistent-string-promotion-generation7-preservation-jobs-v1','future_root_launcher':str(E/'persistent-string-promotion-generation7-preservation-root-source-v1/launch.py'),'future_worker':str(H/'worker.py'),'additional_control_refs':extra}
raw=(json.dumps(params,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
with(H/'PARAMETERS.resolved.json').open('xb')as f:f.write(raw)
print(json.dumps({'parameters':{'path':str(H/'PARAMETERS.resolved.json'),'sha256':hashlib.sha256(raw).hexdigest()},'additional_control_refs':len(extra),'history':history_ref,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
