"""Build inert source protocol artifacts only; no actual capsule, input, scan, preparation or gate access."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v2'
SELF=H/'review.py';SOURCE_SHA='af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b'
def sha(b):return hashlib.sha256(b).hexdigest()
def ref(p,h=None):return {'path':str(p),'sha256':h}
def save(name,value):
 b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with(H/name).open('xb')as f:f.write(b)
 return ref(H/name,sha(b))
raw=SELF.read_bytes();assert sha(raw)==SOURCE_SHA;n={'__name__':'_source_protocol','__file__':str(SELF)};exec(compile(raw,str(SELF),'exec'),n)
modules,helpers,checked,source_raw=n['load_sources']() # Exact source files only; no helper resource/scan call.
p=modules['preparation'];collector=modules['collector'];acceptance=modules['preparation_acceptance_contract']
assert set(n['PREPARATION_ACCEPTANCE_FIELDS'].split())==set(acceptance['exact_fields'])and len(acceptance['exact_fields'])==24
assert acceptance['future_record_path']==str(n['ROOT_PREPARATION_ACCEPTANCE'])and acceptance['preparation_result_path']==str(p['DEST']/'preparation-result.json')and acceptance['history_path']==str(p['DEST']/'post-disposition-history.json')
assert acceptance['tool_terminal_collection_path']==modules['preparation_contract']['collection_path']
writer=E/'persistent-string-promotion-gate-materialization-source-v1'
writer_pins={str(writer/'materialize.py'):'8bc23aad9e98ace228a766693bf2c76033358b9d951a83db7becfc019e02ceb4',str(writer/'command-template.json'):'603045799c8fe526709b8188846f925dd3e7cc536f47b8131001504a055889a9',str(writer/'guard-command-template.json'):'9a503df6d5db5c1e4ea3d55101b4962553df06f7f6f0fb543896663186946311',str(writer/'root-request-template.json'):'7495e54cceaf2a3cd692a27c5e2915a3361bdabd059ee3aed3bc5479f03205f6',str(writer/'terminal-collection-contract.json'):'34a9fc770ccc86bb8a07a1b4d61b169bf4691fabc6ccbc31901abcb82b6d3e71',str(C/'persistent-string-promotion-gate-materialization-independent-source-review-v1.json'):'3b270c3072021377b2f11cf8fcf4ce290d3e3b52c6b00b53e3830535a040bf6a'}
for path,digest in writer_pins.items():assert sha(Path(path).read_bytes())==digest,path
writer_requirements={'schema':'persistent_string_promotion_final_boundary_review_writer_closure_requirements_v1','fixed_source_control_pins':writer_pins,
 'required_writer_root_source_review_path':str(C/'persistent-string-promotion-gate-materialization-root-source-review-v1.json'),
 'required_writer_root_source_review_sha256':None,
 'root_driver_source_clearance_obligation':'Include all fixed writer pins and the separately cleared writer root-source-review descriptor in the driver root-source-review.checked_files before actual capsule freeze. Include any additional source/control closure the root reviewed.',
 'runtime_enforcement':'Existing source_clearance requires every driver root-source-review.checked_files entry verbatim in capsule.input_refs. Writer derive_final_map independently requires its fixed source and root review before adding only the peer report.',
 'cycle_boundary':'Writer actual request, issuance, gate and external peer-terminal acceptance remain outside the gate input map. Driver outcome, physical/resource observations and full tool collection also remain outside it.',
 'actual_records_read':False,'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
writer_ref=save('writer-closure-requirements.json',writer_requirements)
argv=list(modules['preparation_template']['argv']);assert len(argv)==9 and argv[-1]is None
argv[5:]=[str(SELF),SOURCE_SHA,SOURCE_SHA,None]
command={'schema':'persistent_string_promotion_final_boundary_review_command_template_v2','argv':argv,'cwd':str(R),'capsule_path':str(n['CAPSULE']),
 'only_null_argument':'exact actual root capsule SHA256 after complete map and source clearance are frozen','actual_command_request':None,'actual_root_capsule':None,'actual_tool_terminal_collection':None,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
command_ref=save('command-template.json',command)
capsule={k:None for k in n['CAPSULE_FIELDS'].split()};capsule.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',source=ref(SELF,SOURCE_SHA),root_source_review=ref(n['ROOT_REVIEW']),input_refs={},
 original_binding=ref(p['BINDING'],p['BINDING_SHA']),original_preparation=ref(p['DEST']/'preparation-result.json'),preparation_collection=ref(modules['preparation_contract']['collection_path']),preparation_outcome=ref(modules['preparation_contract']['outcome_path']),
 scan_activation=ref(collector['ACTIVATION']),scan_collection=ref(E/'persistent-string-promotion-final-absence-root-launch-v2/tool-terminal-collection.json'),scan_outcome=ref(collector['OUT']/'outcome.json'),scan_raw=ref(collector['OUT']/'raw-scan.json'),final_absence=ref(collector['OUT']/'root-one-shot-absence.json'),
 all_relevant_controls_listed=False,no_intervening_command_jobs=False,actual_review_authorized=False,proof_acceptance=False,full_port_complete=False)
assert len(capsule)==20;capsule_ref=save('capsule-template.json',capsule)
tree=ast.parse(raw);main=next(x for x in tree.body if isinstance(x,ast.FunctionDef)and x.name=='main');outcome=next(x.value for x in main.body if isinstance(x,ast.Assign)and any(isinstance(y,ast.Name)and y.id=='outcome'for y in x.targets));outcome_fields=[x.value for x in outcome.keys];assert len(outcome_fields)==19
terminal={'schema':'persistent_string_promotion_final_boundary_review_terminal_contract_v2','collection_schema':'persistent_string_promotion_final_boundary_review_actual_tool_terminal_collection_v1',
 'collection_path':str(E/'persistent-string-promotion-final-boundary-review-root-launch-v1/tool-terminal-collection.json'),
 'collection_fields':'schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split(),
 'start_fields':'tool arguments tool_result'.split(),'poll_fields':'tool arguments tool_result recorded_utc'.split(),
 'outcome_schema':'persistent_string_promotion_final_boundary_review_outcome_v1','outcome_path':str(n['OUT']/'outcome.json'),'successful_outcome_fields':outcome_fields,
 'successful_status':'complete_independent_boundary_review_passed_not_compiler_or_proof_acceptance','successful_file_keys':['resources','physical_capture','review_result','independent_review'],
 'expected_argv_origin':'reviewed exact9 command template with final null replaced only by actual capsule SHA; never infer expected argv from collected command',
 'stdout_encoding':'compact sorted finite JSON plus newline; byte-identical successful persisted outcome',
 'unchanged_post_validator':n['source_ref']('post'),'schema_only_collection_adapter_permitted':True,'terminal_exit_code_required':0,'all_start_poll_terminal_returns_required':True,'synchronous_terminal_without_session_or_polls_supported':True,
 'root_must_accept_actual_terminal_before_writer_request':True,'tool_collection_and_peer_observations_outside_final_gate_input_map':True,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
terminal_ref=save('terminal-collection-contract.json',terminal)
source_controls={str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v3.json'):'14bfa5cb5956df7b4c29a4278b3bb261054038d57153974d06c5a1791cc85d54',str(C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json'):'d657df551550ef62c3e70bd04081f4b465ae93f7394028297e53042bd76f3fec',str(C/'persistent-string-promotion-final-absence-root-source-review-v3.json'):'5a9b2aa7f464d79128a2d0b7310e96b2bd1cbf6b571e33994423dd5b32a5dd3c'}
for path,digest in source_controls.items():assert sha(Path(path).read_bytes())==digest,path
contract={'schema':'persistent_string_promotion_final_boundary_review_source_contract_v2','source':ref(SELF,SOURCE_SHA),'command_template':command_ref,'capsule_template':capsule_ref,'terminal_contract':terminal_ref,'writer_closure_requirements':writer_ref,
 'scope':'Independent actual retained-byte final-boundary review only. No process scan, command child, root gate issuance, compiler or proof acceptance.',
 'capsule_fields':n['CAPSULE_FIELDS'].split(),'capsule_path':str(n['CAPSULE']),'root_source_review_path':str(n['ROOT_REVIEW']),'report_path':str(n['REPORT']),
 'report_schema':'persistent_string_promotion_v7_independent_final_boundary_review_v1','report_field_count':19,
 'input_topology':[
 'Root capsule input_refs includes all eventual gate inputs except capsule and future peer report. Gate and all peer output paths are excluded.',
 'Driver authenticates capsule separately and adds only its descriptor. Report.checked_files equals that exact captured map. Writer adds only the future report descriptor.',
 'Every original preparation input remains present. Only binding.input_refs is expanded; full unchanged V4 prepare returns identical13 other fields, exact history and complete leader/control/session vectors.',
 'The complete driver root-source-review.checked_files map must be included; root must include the fixed writer source/templates/peer and its separately cleared root review as specified by writer-closure-requirements.',
 'Peer observations, outcome and full11 tool collection remain external to avoid cycles. Root independently accepts the actual peer terminal before writer authorization.'
 ],
 'fixed_source_dependencies':{str(path):digest for path,digest in n['SOURCES'].values()},'explicit_bootstrap_source_pins':n['BOOTSTRAP_SOURCES'],'source_control_pins_rehashed_without_reference_map_dereference':source_controls,
 'historical_control_pins_not_opened_as_source_author':{path:digest for path,digest in n['REQUIRED_CONTROL_PINS'].items()if path not in source_controls},
 'future_actual_acceptance':{'path':str(n['ROOT_PREPARATION_ACCEPTANCE']),'sha256':None,'source_contract':n['source_ref']('preparation_acceptance_contract'),'field_count':24,
 'binding':'Digest must be present in actual capsule.input_refs. Exact result/history/full11 collection links, actual session, primitive counts and terminal zero, four true/eight false scope fields and chronology are verified independently. Original count plus exactly one generated history is required.'},
 'fixed_capture_source_census':{'input_files':p['EXPECTED_FILES'],'input_bytes_per_pass':p['EXPECTED_BYTES'],'scope':'Reviewed source constants only; no actual input observation by source author.'},
 'canonical_capture':{'source':n['source_ref']('capture'),'max_files':8192,'max_leaf_bytes':256*2**20,'max_total_bytes':2*2**30,'report_slot_and_bytes_reserved':True,'two_independently_opened_full_reads':True,
 'root_leaf_identity_compared_to_independent_capture':True,'cross_phase_ancestor_nlink_equality_claimed':False,'current_leaf_and_ancestor_identity_closure_on_both_reads':True,'physical_python_alias_observed':False},
 'resource_admission':{'minimum_effective_headroom_bytes':11*2**30,'scope':'Review-only read admission; observation outside exact19 report. No child, lock or compiler authority; later compiler must perform its own fresh checks.'},
 'bootstrap_scope':'The unchanged isolated loader hashes canonical Python retain=False before main caps. Fixed authenticated source reads, capsule capture (256MiB leaf cap then64MiB JSON cap) and root source-clearance bytes precede the11GiB review admission. All selected leaves including Python/bootstrap controls then receive complete retained and independent streamed reads and final identities.',
 'validation_chain':['Exact actual preparation V3 full11 terminal against frozen9argv template, successful20-field outcome and all9 artifacts, full2988-leaf source census and both complete root journals/identities.','Exact24 root acceptance through authenticated capsule map; no persisted success or root Boolean substitutes for the actual collection.','Full unchanged V4 prepare with independent retained buffers and only expanded input_refs, including exact V9 shared closure and all unchanged V6/V8 production predicates.','Exact collectorV3 full11 terminal, original prepared result, activation, raw7 scan and13 projection; strict guard reparses every row, followed by full unchanged V8 validate_absence and selected unchanged V6 predicates.','Exact unchanged19-field report with root29, historical baseline, derived history and final root absence anchors. No fake gate or issuance is passed to boundary_review; real writer later performs full materialize/validate.'],
 'chronology':'Collected preparation <= root acceptance <= scan activation <= raw scan <= scan terminal <= capsule <= observed independent UTC. latest_history <= raw scan. No scan-to-gate TTL is invented; existing120s scan activation and issued-gate dispatch checks stay separate.',
 'failure_preservation':'Exclusive unused OUT; failures retain capture inventories, journals, closures and errors when available. Pre-directory and persistence failures remain in actual tool stdout. A persisted report or outcome alone never establishes actual terminal success.',
 'verification_scope':'57 author protocol cases and15 explicitly mocked lifecycle cases, plus125 independently authored source cases. No full actual validation or actual records are accessed as source author. Canonical helper authorship is separate from independent driver review.',
 'source_only':True,'actual_boundary_review_passed':False,'actual_input_records_read':False,'actual_acceptance_record_issued':False,'execution_authorization':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
contract_ref=save('CONTRACT.json',contract)
# Verify the two original source fixtures remain exactly reproduced, without writing their originals.
for a,b in [('fixture-results.json','fixture-results-reproduction.json'),('lifecycle-results.json','lifecycle-results-reproduction.json')]:assert(H/a).read_bytes()==(H/b).read_bytes()
print(json.dumps({'contract':contract_ref,'command_template':command_ref,'capsule_template':capsule_ref,'terminal_contract':terminal_ref,'writer_requirements':writer_ref,'source_only':True,'full_port_complete':False},sort_keys=True))
