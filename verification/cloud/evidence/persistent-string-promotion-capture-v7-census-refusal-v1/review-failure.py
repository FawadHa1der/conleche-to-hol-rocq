"""Root review of a failed preflight and exact restoration; no capture dispatch."""
import datetime, hashlib, json, shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'capture-v7-census-refusal-v1');O=E/(P+'boundary-preparation-root-launch-v7');A=E/(P+'boundary-preparation-v7');checked={}
def raw(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def utc(s):
 d=datetime.datetime.fromisoformat(s.replace('Z','+00:00'));assert d.tzinfo is not None;return d
collection=doc(O/'tool-terminal-collection.json');outcome=doc(A/'outcome.json');request=doc(O/'command-request.json')
assert set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())
assert collection['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'
assert collection['session_id']==39652 and collection['direct_tool_terminal_collected']is True
start=collection['start'];assert set(start)=={'tool','arguments','tool_result'}and start==doc(O/'start.json')
assert start['tool']=='exec_command'and start['arguments']==request['arguments']and start['tool_result']['session_id']==39652
assert start['tool_result']['output']==''and 'exit_code'not in start['tool_result']
assert len(collection['collections'])==1
poll=collection['collections'][0];assert set(poll)=={'tool','arguments','tool_result','recorded_utc'}and poll==doc(O/'poll-001.json')
assert poll['tool']=='write_stdin'and poll['arguments']['session_id']==39652 and poll['arguments']['chars']==''
assert type(poll['tool_result']['exit_code'])is int and poll['tool_result']['exit_code']==1
assert {k:collection[k]for k in ('tool','arguments','tool_result')}=={k:poll[k]for k in ('tool','arguments','tool_result')}
assert json.loads(poll['tool_result']['output'])==outcome
assert len(poll['tool_result']['output'].splitlines())==1
rp=C/(P+'boundary-preparation-root-disposition-v7.json');activation=doc(rp,'6598b05756ad7ad08a008622b3488dcccb743a09044c79b9ac3667990f9b93e9')
template=doc(E/(P+'boundary-preparation-source-v6/command-template.json'),'b40d35be08ab40643e65c0f2ceeff6b010d95d7405bd33e2cc7f05faca20c405')
argv=list(template['argv']);assert argv[-1]is None;argv[-1]=checked[str(rp)]
assert shlex.split(request['arguments']['cmd'])==argv and request['arguments']['workdir']==str(R)
assert request['root_request']==ref(rp)and outcome['root_request']==ref(rp)
assert outcome['source_arguments']==[argv[5],argv[7],argv[8]]
assert outcome['error']=={'type':'ValueError','message':'exact selected input byte census'}
for k in ('captured_input_count','captured_input_bytes','second_full_read_count','final_identity_check_count'):assert type(outcome[k])is int and outcome[k]==0
for k in ('fixed_outputs_complete','full_production_prepare_returned','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert outcome[k]is False
assert outcome['failure_observation']is None and 'preflight' in outcome['traceback']
assert utc(activation['issued_utc'])<=utc(outcome['started_utc'])<=utc(outcome['finished_utc'])<=utc(poll['recorded_utc'])<=utc(collection['recorded_utc'])
assert set(outcome['files'])=={'checked_input_refs','declared_input_refs','metadata_capture','source_arguments'}
for r in outcome['files'].values():raw(r['path'],r['sha256'])
assert doc(A/'checked-input-refs.json')=={}
binding=doc(E/(P+'boundary-selection-v7-draft/boundary-bindings.draft.json'),'e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683')
assert doc(A/'declared-input-refs.json')==binding['input_refs']and len(binding['input_refs'])==7570
assert not(E/(P+'boundary-bindings-v6')).exists()
for name in ('first-pass.jsonl','second-pass.jsonl','input-inventory.json'):assert not(A/name).exists()
restoration=doc(H/'restoration.json');restored=Path(restoration['restored_path']);raw(restored,restoration['restored_sha256'])
assert restoration['restored_sha256']=='f339b4b5da80409383360928742a783b7c1c5010b04aa20a9f7f93c6cbfc2f9d'and len(raw(restored))==6075
held=restoration['preserved_new_source'];raw(held['path'],held['sha256']);assert held['sha256']=='580877dc857fad4731279903a903574911ef9464bcba49438c838f5859960ad5'and len(raw(held['path']))==8828
priorpath=C/(P+'boundary-selection-root-draft-review-v6.json');prior=doc(priorpath,'e0de38303eef9f7a96276b7aac8c0812f2a43172f0e46cd99581b1c60d20b39f')
assert prior['checked_files'][str(restored)]==held['sha256']and binding['input_refs'][str(restored)]==restoration['restored_sha256']
census=doc(E/(P+'boundary-selection-v7-draft/leaf-size-metadata-final.json'),'20a25daef3056ebffb5a06f36ec9a727238ebe315efd06666a73128af8e858b6')
assert len(census['leaves'])==7570 and all(Path(p).lstat().st_size==row['size']for p,row in census['leaves'].items())
assert sum(Path(p).lstat().st_size for p in census['leaves'])==census['total_stat_bytes']==1638318523
doc(H/'restoration-tool-return.json');doc(O/'issue-tool-return.json');doc(O/'resource-observation.json');raw(Path(__file__).resolve())
result={'schema':'persistent_string_promotion_capture_v7_census_failure_root_disposition_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'failed_preflight_preserved_historical_helper_restored_fresh_reviewed_retry_required','tool_session':39652,'tool_terminal_exit_code':1,'full_tool_terminal_collected':True,'tool_terminal_collection':ref(O/'tool-terminal-collection.json'),'failure_outcome':ref(A/'outcome.json'),'checked_files':dict(sorted(checked.items())),'payload_read_count':0,'actual_prepare_called':False,'gate_issued':False,'ordinary_proof_or_audit_job_created':False,'restoration':ref(H/'restoration.json'),'superseded_selection_root_review':ref(priorpath),'superseded_review_not_authority_for_new_admission':True,'collision_source':held,'canonical_historical_helper_restored':ref(restored),'current_stat_census_matches_original':True,'selected_payload_hashes_reverified':False,'current_process_absence_observed':False,'root_cause':'Root helper path collision overwrote one selected historical source; strict capture census refused before payload reads.','proof_sources_modified':False,'historical_failure_and_colliding_review_preserved':True,'actual_full_preparation_accepted':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=C/(P+'boundary-preparation-v7-census-failure-root-disposition-v1.json');b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'disposition':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'actual_full_preparation_accepted':False,'full_port_complete':False}))
