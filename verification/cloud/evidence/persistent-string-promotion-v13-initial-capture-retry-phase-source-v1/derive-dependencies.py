"""Fixed retry-ledger dependency addendum; source/metadata only, no admission."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
fixed={
 'historical_ledger':(E/'persistent-string-promotion-v13-initial-capture-phase-source-v1/ledger-v4.json','717c0678f90d4fed68a96f90e01dc1f439de283b608761c489968e5f36d9a4b7'),
 'historical_failure_metadata_pins':(E/'persistent-string-promotion-v13-initial-capture-failure-metadata-source-v1/INPUTS.json','1c59012d30c89c4378b044d3b3f4d108e968e5b4eebd631d49e69cfb8be0255e'),
 'historical_failure_outcome':(E/'persistent-string-promotion-boundary-preparation-v10/outcome.json','1dd602a28f5460362aa9dc4dfca5b734e559e8f8ec3e33d3a78fe8db9dd8e56d'),
 'actual_static3_generation':(E/'persistent-string-promotion-v13-next-selection-root-static-v1/source-generation.json','61941449e7054d5351e163440e8bff209d9a61903ea3ef4b82a2df49d1f1379b'),
 'retry_role_contract':(E/'persistent-string-promotion-boundary-selection-v11-draft/role-static-contract-v1/contract-v1.json','26835a71806d796e19f684fa26e642ab660fa74d0637ace97c3f94f141801fa2'),
 'pending_selection_template':(E/'persistent-string-promotion-boundary-selection-v11-draft/configuration.pending.json','de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865')}
docs={};pins={}
for name,(p,h)in fixed.items():
 b=p.read_bytes();assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h
 docs[name]=json.loads(b);pins[name]={'path':str(p),'sha256':h,'bytes':len(b)}
old=docs['historical_ledger'];limits=docs['retry_role_contract']['limits'];paths=docs['retry_role_contract']['paths']['capture'];f=docs['historical_failure_metadata_pins'];out=docs['historical_failure_outcome'];template=docs['pending_selection_template']
assert out['captured_input_count']==f['expected_input_count']==15714 and out['captured_input_bytes']==f['expected_input_bytes']==1879111469
assert out['full_production_prepare_returned']is False and out['second_full_read_count']==out['final_identity_check_count']==0
for key,label in [('inventory','inventory'),('first_journal','first-pass.jsonl'),('declared','declared_input_refs'),('checked','checked_input_refs')]:
 ref=f['refs'][key];assert out['files'][label]=={k:ref[k]for k in ['path','sha256']}
assert limits=={'aggregate_bytes':2147483648,'capsule_report_reserved_slots':2,'capture_history_reserved_slots':1,'files':16384,'leaf_bytes':268435456,'necessary_provider_physical_max_bytes':1947615720,'prepared_context_construction_peak_bytes':1179744,'provider_failed_whole_bytes':132759064,'provider_index_bytes':16777216,'provider_work_bytes':50331648}
pending=template['pending_pre_selection_descriptors'];assert len(pending)==6 and all(v is None for v in pending.values())
assert docs['retry_role_contract']['phase_equations']['captured_preparation']=='S_C disjoint-union H'
changed=[
 {'name':'binding','old':f['refs']['binding'],'future_path':paths['BINDING'],'future_sha256':None,'recompute':'Exact selected map, N, encoded binding length, raw binding length and every dependent H/Q expression.'},
 {'name':'capture_source','old':f['refs']['capture_source'],'future_path':paths['SELF'],'future_sha256':None,'recompute':'Exact source length and AST/lifetime conservation; concrete source must pin final binding.'},
 {'name':'capture_root_review','old':f['refs']['capture_root'],'future_path':paths['RUNNER_REVIEW'],'future_sha256':None,'recompute':'Exact current source clearance and metadata decode width.'},
 {'name':'capture_attempt','old_path':str(E/'persistent-string-promotion-boundary-preparation-v10'),'future_path':paths['ATTEMPT'],'recompute':'Journal/inventory/metadata/output path widths; no current output existence or absence inferred.'},
 {'name':'request','old':f['refs']['request'],'future_path':paths['REQUEST'],'future_sha256':None,'recompute':'Bound from the exact future request template and issuer encoding; old 1510-byte actual request is historical only.'},
 {'name':'role_contract','old_path':str(E/'persistent-string-promotion-boundary-selection-v10-draft/role-static-contract-v1/contract-v2.json'),'old_sha256':'f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e','current':pins['retry_role_contract'],'recompute':'Use current initial SC+H stage equations and unchanged caps; do not expand nested descriptors into selection.'}]
future_inputs=[
 {'name':'resolved_configuration_and_complete_selection_declaration','descriptor':None,'requires':'All six exact template slots resolved; finite reviewed planner closure; declaration must match final binding input_refs exactly.'},
 {'name':'root_actual_new_stat_census','descriptor':None,'requires':'Exact new selection domain and declared hashes; every size and sorted first-pass prefix envelope. Advisory stat observations are not physical hash/identity capture.'},
 {'name':'concrete_capture_source_and_root_peer_reviews','descriptor':None,'known_capture_path':paths['SELF'],'known_root_path':paths['RUNNER_REVIEW'],'requires':'Authenticate complete source and reader/serializer behavior after source generation.'},
 {'name':'concrete_request_command_terminal_templates_and_issuer_source_reviews','descriptor':None,'requires':'Exact concrete argv/loader/raw lifetime, request encoding, metadata reads and unchanged fresh issuer gates.'},
 {'name':'new_identity_width_serializer_projection','descriptor':None,'requires':'New paths and ancestor/leaf identity decimal widths; independently derive inventory V, first/second journal J1/J2, and map M. Width projections remain conditional until actual capture.'},
 {'name':'new_history_and_successful_result_projection','descriptor':None,'requires':'Build from new binding values and complete selected map; source-only forecast cannot assert MAT.prepare returned successfully.'}]
quantities=[
 {'symbol':'N,P_SC,S','old':[15714,1879111469,1879878851],'retry':None,'dependency':'New final input_refs and matching root actual census; S=max over sorted paths of prior-size sum+2*current-leaf size.'},
 {'symbol':'H','old':142293,'retry':None,'dependency':'Canonical MAT history schema/issuer/FALSE plus binding.recorded_utc, auditor_bundle.root_disposition, post_disposition_jobs and all_known_control_pids. SC additions alone do not change H. History path changes history_ref/Q, not H bytes; same width does not imply same hash.'},
 {'symbol':'Q','old':3243304,'retry':None,'dependency':'Exact complete_input_refs including generated H; history_ref, leaders, required pids, sessions, latest time, archive representation and prepare-only representation summary N/P plus fixed policy witness. Old Q was only a successful-shape projection, never produced by failed capture.'},
 {'symbol':'V,J1,J2,M','old_historical_widths':[16003938,16328537,None,2883764],'retry':None,'dependency':'New exact metadata row shapes/path/identity widths. No second-pass journal was produced in the old failed attempt; equality with J1 is conditional on future source/identities.'},
 {'symbol':'B','old':3209725,'retry':None,'dependency':'len(concrete loader-bound capture source)+len(raw final binding)+len(MAT source)+exact source-derived request byte maximum. New templates/issuer may change the old two-NULL/32-ASCII-UTC assumption.'},
 {'symbol':'Benc','old':3124899,'retry':None,'dependency':'Length of MAT.encode(new binding), separately from raw binding length. Recheck Q>=Benc before retaining the old 3*Q allowance; otherwise use 3*max(Q,Benc) for sequential result/binding serializations.'},
 {'symbol':'Cref','old':1179744,'retry_conditionally_reusable':1179744,'dependency':'Current role contract retains the cap-based allowance; reuse also requires unchanged prepared-context source proof, count cap and representation. It is not a whole-Python-heap bound.'}]
report={'schema':'promotion_v13_retry_initial_capture_dependency_addendum_v1','checked_source_metadata':pins,'historical_ledger_preserved':True,'historical_actual_widths_metadata':{k:f['refs'][k]for k in ['inventory','first_journal','declared','checked','request','source_arguments','metadata_capture','outcome']},'historical_failed_attempt_only':{'captured_files':15714,'captured_bytes':1879111469,'prepare_returned':False,'second_pass_count':0,'final_identity_count':0,'history_or_successful_result_produced':False},'actual_static3_file_descriptors':docs['actual_static3_generation']['actual_placed_files'],'pending_selection_slot_names':sorted(pending),'path_and_source_rebinding':changed,'future_concrete_reader_inputs':future_inputs,'quantities_requiring_rederivation':quantities,'unchanged_caps_from_current_role_contract':limits,
 'retry_provider_equation':'T=P_SC+H+16777216+50331648+132759064 <= 2147483648; N+1<=16384, each physical/generated leaf<=268435456. Neither N nor P_SC nor H has a retry value here.',
 'retry_six_stage_payload_formulas':['B+3*V','S+B+3*J1','T+B+Cref+H+3*max(Q,Benc)','T+B+Cref+H+Q+2*1048576+3*J2','T+B+Cref+H+Q+max(J1,J2)','T+B+Cref+H+Q+3*M'],
 'formula_limits':'Same six source-ledger stages, conditional payload/reservation allowances only. New AST must conserve lifetimes; parsed heap/serializer object overhead and separate fixed metadata/error encodings remain the old explicitly unproved obligations. No failure-output or whole-process bound is invented.',
 'phase_separation':'Initial capture is exactly SC plus generated H. Later U/K/R maps, slots, stored artifacts and actual stage budgets remain separate mandatory gates; the historical later-U lower bound is not a retry initial-stage or final-fit claim.',
 'unchanged_resource_gate_requirement':'Authenticate the future issuer source and preserve its fresh min(host MemAvailable,cgroup limit-current)>=11GiB and disk>=4GiB gate; prior resource/absence observations are not reused. No current observation is made here.',
 'concrete_retry_ledger_ready':False,'concrete_retry_count':None,'concrete_retry_physical_bytes':None,'concrete_retry_provider_total':None,'future_session':None,'new_request_or_capture_performed':False,'payload_read_or_stat':False,'provider_prepare_or_consumer_executed':False,'current_resource_or_absence_claim':False,'execution_authorization':False,'initial_stage_admission':False,'final_U_K_R_budget_admitted':False,'hard_heap_or_RSS_bound_proved':False,'proof_acceptance':False,'full_port_complete':False}
target=O/'dependency-addendum-v1.json';raw=(json.dumps(report,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
with target.open('xb')as fp:fp.write(raw)
print(json.dumps({'report':{'path':str(target),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)},'checked_metadata_files':len(pins),'retry_count':None,'retry_bytes':None,'concrete_ledger_ready':False,'full_port_complete':False},sort_keys=True))
