"""Freeze completed finite actual review. Rehash metadata/source; raw stream hashes come from the preserved actual capture."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'hol-remaining100-success-portable-independent-actual-v1'
S=E/'hol-remaining100-success-portable-independent-actual-procedure-v1'
REPORT=C/'hol-remaining100-success-portable-independent-actual-review-v1.json'
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(p,d=None):
 b=Path(p).read_bytes();assert len(b)<=32*2**20
 if d is not None:assert sha(b)==d,str(p)
 return b
def ref(p):return {'path':str(p),'sha256':sha(raw(p))}
def save(p,v):
 with p.open('x') as f:json.dump(v,f,sort_keys=True,indent=2);f.write('\n')
actual=json.loads(raw(P/'review.json','20b46e79913bee202c1a5b3fed3d9bd20f3e7e9caf03e8a6e1668535c3bbfbcc'))
assert actual['status']=='passed' and actual['actual_review_passed'] is True and actual['blocking_findings']==[]
assert actual['check_count']==len(actual['checks'])==92 and len(actual['file_observations'])==35
result=actual['result'];assert len(result['later_historical_leaders'])==236 and len(result['later_known_controls'])==20
assert len({r['pgrp'] for r in result['later_historical_leaders']})==236
metrics=result['resource_metrics'];assert metrics['sample_count']==53
capture={p:r['sha256'] for p,r in actual['file_observations'].items()}
for r in actual['file_observations'].values():assert r['before']==r['after'] and r['bytes']==r['before']['size']
collection=json.loads(raw(P/'tool-collection.json'));assert collection['tool_result']['exit_code']==0 and collection['tool_result']['chunk_id']=='858d3e'
terminal=json.loads(collection['tool_result']['output']);assert terminal['sha256']==ref(P/'review.json')['sha256'] and terminal['status']=='passed' and terminal['error'] is None
source_manifest=json.loads(raw(S/'manifest.json','c5ccd2a562cf7e1908e8f7d2b925bb46b4f3b51e86985d479e44654fefbdd78e'))
raw(S/'freeze.json','0111c57f4eb5132f6d181fa96db6abc09aea5fc6077f6427283aaa31e5726c4d')
pins=dict(source_manifest['checked_files'])
for p,d in capture.items():
 assert p not in pins or pins[p]==d
 pins[p]=d
failure=C/'hol-remaining100-success-portable-precommand-failure-root-disposition-v1.json'
raw(failure,'0d51437458dcaac9fc725394d619c015a733748625338677c6e8bb7ab2ee7e67');pins[str(failure)]=ref(failure)['sha256']
for p in (P/'review.json',P/'tool-collection.json',P/'freeze-review.py',S/'manifest.json',S/'freeze.json',E/'hol-remaining100-success-portable-independent-actual-procedure-freeze-collection-v1.json'):
 pins[str(p)]=ref(p)['sha256']
raw_paths={p for p in capture if p.endswith('/whole-successful-producer-and-auditor.tar.gz') or '.tar.gz.part-' in Path(p).name}
assert len(raw_paths)==4
for p,d in pins.items():
 if p not in raw_paths:raw(p,d)
report={'schema':'hol_remaining100_success_portable_independent_actual_review_v1','reviewer':'hol_outer_peer',
 'status':'actual_decoder_byte_review_passed','actual_review_passed':True,'independent_actual_review_complete':True,
 'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'compiler_launch_authorized':False,'execution_authorization':False,
 'scope':'complete actual decoder collection, retained source/admission/history, receipt/resource series, five outputs and independently streamed whole/ordered parts',
 'actual_decoder_session':87689,'actual_decoder_exit_code':0,'actual_collection':result['tool_collection'],
 'actual_receipt':result['receipt'],'root_observation':result['root_observation'],'precommand_failure_disposition':ref(failure),
 'review_driver':ref(S/'review-actual.py'),'review_source_manifest':ref(S/'manifest.json'),'review_source_freeze':ref(S/'freeze.json'),
 'review_observation':ref(P/'review.json'),'review_tool_collection':ref(P/'tool-collection.json'),
 'review_tool_exit_code':0,'review_tool_chunk':'858d3e','actual_review_checks':92,'fictional_source_cases':40,
 'actual_failed_review_attempts':0,'all_review_attempts_retained':True,
 'complete_start_all_polls_terminal_checked':True,'frozen_V2_command_argv_checked':True,
 'closed_control_identities_and_parent_chain_checked':True,'complete_prelaunch23518_history_checked':True,
 'new_history_leader':result['leader'],'new_history_control_pids':result['control_pids'],
 'launcher_identity':result['launcher_identity'],'runner_identity':result['runner_identity'],
 'later_historical_leader_count':236,'later_known_control_count':20,
 'later_historical_leaders':result['later_historical_leaders'],'later_known_controls':result['later_known_controls'],
 'later_history_is_live_absence':False,'resource_metrics':metrics,
 'decoder_verification_report_authenticated':True,'decoder_tar_member_count':1645,'decoder_file_bytes':642351669,
 'raw_byte_reconstruction':result['raw_byte_reconstruction'],'portable_parts_byte_reconstruction_verified':True,
 'all_five_output_hashes_checked':True,'all_named_metadata_reread_unchanged':True,'three_exact_directory_memberships_checked':True,
 'captured_file_count':35,'captured_file_sha256':capture,'checked_files':pins,
 'raw_whole_and_parts_streamed_once_by_peer':True,'raw_stream_identity_before_after_unchanged':True,
 'all45root_input_files_reread_by_peer':False,'root_separate45_file_observation_remains_bound':True,
 'original_member_paths_opened':False,'archive_extracted':False,'additional_archive_parser_executed':False,
 'current_process_resource_state_or_lock_probed':False,'installed_toolchain_binaries_opened':False,'compiler_or_kernel_executed':False,
 'original42729_terminal_still_lost':True,'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
 'accepted_HOL_replay_units_unchanged':342,'standalone_full_prior_evidence_closure':False,
 'remaining_root_requirement':'root disposition and fresh complete scheduling admission are required before any later ordinary job; this review creates neither'}
save(REPORT,report);pins[str(REPORT)]=ref(REPORT)['sha256']
manifest={'schema':'hol_remaining100_success_portable_independent_actual_manifest_v1','checked_files':pins,'file_count':len(pins),
 'captured_raw_files_not_reread_during_metadata_freeze':sorted(raw_paths),'actual_review_passed':True,
 'source_and_named_metadata_rehashed_at_freeze':True,'proof_acceptance':False,'full_port_complete':False}
save(P/'manifest.json',manifest)
freeze={'schema':'hol_remaining100_success_portable_independent_actual_freeze_v1','report':ref(REPORT),'manifest':ref(P/'manifest.json'),
 'observation':ref(P/'review.json'),'tool_collection':ref(P/'tool-collection.json'),'source_freeze':ref(S/'freeze.json'),
 'actual_review_passed':True,'independent_actual_review_complete':True,'blocking_findings':[],
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'freeze.json',freeze)
for p,d in pins.items():
 if p not in raw_paths:raw(p,d)
print(json.dumps({'report':ref(REPORT),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),'file_count':len(pins),
 'actual_review_passed':True,'independent_actual_review_complete':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
