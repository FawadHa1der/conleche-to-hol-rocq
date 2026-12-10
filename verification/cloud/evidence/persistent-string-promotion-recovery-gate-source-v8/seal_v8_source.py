"""One-shot source-only seal of the completed V8 candidate. No actual input reads.

Reads this owned source/test directory and the explicit retained source whitelist
only. Outputs are exclusive; it cannot overwrite an existing seal.
"""
from pathlib import Path
import ast
import hashlib
import json

HERE=Path(__file__).resolve().parent
C=HERE.parents[1];ROOT=C.parent.parent;E=C/'evidence'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def write(path,value):
 raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with path.open('xb') as stream:stream.write(raw)
 return desc(path)
def desc(path):
 raw=path.read_bytes();return {'path':str(path.relative_to(ROOT)),'sha256':sha(raw),'bytes':len(raw)}
def absolute_desc(path):
 value=desc(path);return {'path':str(path),'sha256':value['sha256']}
assert not (HERE/'manifest.json').exists()
scope={'__name__':'_source_schema_only'}
exec(compile((HERE/'recovery_operational_v8.py').read_bytes(),'<source schema>','exec'),scope)
plan_path=C/'persistent-string-promotion-launcher-candidate-v8.json';plan=json.loads(plan_path.read_bytes())
guard=E/'run-persistent-string-promotion-guard-v8.py';outer=E/'launch-persistent-string-promotion-actual-v8.py'
for p,h in plan['source_inputs'].items():assert sha(Path(p).read_bytes())==h,p
assert all(x is None for x in plan['actual_anchors'].values()) and len(plan['actual_anchors'])==18
counts=[]
for name in ('components','integration','parent-controls'):
 result=json.loads((HERE/'attempt01'/f'{name}.json').read_bytes())
 assert result['all_passed'] is True
 if name=='parent-controls':assert result['actual_guard_runner_or_full_post_validator_invoked'] is False
 else:assert result['actual_guard_or_outer_run'] is False and result['actual_full_post_validator_run'] is False
 for p,h in result['source_pins'].items():assert sha(Path(p).read_bytes())==h,p
 counts.append(result.get('fictional_checks',result.get('check_count')))
assert counts==[213,98,24]
schemas={name:sorted(scope[name]) for name in ('GATE_KEYS','BUNDLE_KEYS','DISPOSITION_KEYS','BOUNDARY_KEYS')}
schemas.update(schema='persistent_string_promotion_v8_exact_source_schemas_v1',
 absence_keys='schema issuer started_utc finished_utc leaders groups required_absent_pids observations members errors disappeared proof_acceptance full_port_complete'.split(),
 full_post_peer_absence_keys='started_utc finished_utc groups observations members errors disappeared schema leaders all_known_launcher_pids source root_finalizer_source admitted_recovery_context new_receipt new_launcher_start new_runner_start new_control_identities independent_actual_review proof_acceptance full_port_complete'.split(),
 history_keys='schema issuer recorded_utc root_disposition all_jobs_since_disposition_listed all_command_receipts_listed jobs all_known_control_pids proof_acceptance full_port_complete'.split(),
 later_job_keys='session_id role collection outcome launch_start collection_schema outcome_schema exit_code receipt_refs actual_command_count all_command_receipts_listed control_pids preservation'.split(),
 actual_authorization=False,proof_acceptance=False,full_port_complete=False)
write(HERE/'schemas.json',schemas)
gate={k:None for k in scope['GATE_KEYS']}
gate.update(schema='persistent_string_promotion_root_recovery_one_shot_schedule_v7',issuer='root',
 plan=absolute_desc(plan_path),base_plan=plan['base_plan'],guard=absolute_desc(guard),launcher=absolute_desc(outer),
 recipe_sha256=plan['recipe']['sha256'],expected_request_sha256=plan['expected_request_sha256'],
 concrete_recipe=plan['concrete_recipe'],command_argv=plan['command_argv'],resource_contract=plan['resource_contract'],
 destinations=plan['destinations'],input_refs={},auditor_bundle={k:None for k in scope['BUNDLE_KEYS']},
 one_shot=False,serial_slot_assigned=False,all_intervening_jobs_listed=False,all_command_receipts_listed=False,
 proof_acceptance=False,full_port_complete=False)
write(HERE/'inert-root-gate.json',gate)
write(HERE/'inert-actual-bindings.json',{'schema':'persistent_string_promotion_v8_inert_actual_bindings_v1',
 'actual_anchors':plan['actual_anchors'],'root_disposition':None,'post_peer_full_absence':None,
 'post_peer_projection':None,'post_disposition_history':None,'final_root_absence':None,'independent_boundary_review':None,
 'source_root_review':None,'source_peer_review':None,'one_shot_gate':None,'execution_authorization':False,
 'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
conservation=[]
for kind,before,after in [('guard',E/'run-persistent-string-promotion-guard-v6.py',guard),
                         ('outer',E/'launch-persistent-string-promotion-actual-v6.py',outer)]:
 old,new=ast.parse(before.read_bytes()),ast.parse(after.read_bytes())
 prefix1=ast.dump(ast.Module(body=old.body[:-1],type_ignores=[]),include_attributes=False)
 prefix2=ast.dump(ast.Module(body=new.body[:len(old.body)-1],type_ignores=[]),include_attributes=False)
 assert prefix1==prefix2
 defs={n.name:sha(ast.dump(n,include_attributes=False).encode()) for n in old.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 newdefs={n.name:sha(ast.dump(n,include_attributes=False).encode()) for n in new.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 assert all(newdefs[k]==v for k,v in defs.items())
 conservation.append({'role':kind,'base':desc(before),'candidate':desc(after),'complete_prefix_ast_sha256':sha(prefix1.encode()),
                      'unchanged_definitions':defs,'count':len(defs),'global_prefix_preserved':True})
assert sum(row['count'] for row in conservation)==44
write(HERE/'v6-conservation.json',{'schema':'persistent_string_promotion_v8_v6_conservation_v1','records':conservation,
 'complete44_definitions_and_globals_preserved':True,'ordinary_route_literal_V6_delegation':True,'proof_acceptance':False,'full_port_complete':False})
source_extra=[
 C/'persistent-string-promotion-recovery-source-candidate-v7.json',
 E/'persistent-string-promotion-recovery-gate-source-v7/CONTRACT.md',
 E/'persistent-string-promotion-recovery-gate-source-v7/manifest.json',
 E/'persistent-string-promotion-recovery-gate-source-v7/freeze.json',
 E/'persistent-string-promotion-recovery-v7-archive-byte-scope-clarification-v1.md',
 E/'persistent-string-promotion-recovery-v7-gate-field-count-clarification-v1.md',
 C/'persistent-string-promotion-recovery-independent-source-review-v7.json',
 C/'persistent-string-promotion-recovery-receipt-parent-source-review-v7.json',
 E/'persistent-string-promotion-recovery-v7-receipt-parent-review-v1/test_parent.py',
 E/'persistent-string-promotion-recovery-v7-receipt-parent-review-v1/counterexample-stdout.json',
 C/'PERSISTENT_STRING_PROMOTION_RECOVERY_TRANSITION_DESIGN_V1.md',
 E/'persistent-string-promotion-recovery-transition-design-v1/transition_model.py',
 E/'persistent-string-promotion-recovery-transition-design-v1/unchanged-function-ast-contract.json',
 C/'hol-remaining100-completed-audit-post-independent-source-review-v2.json',
 E/'hol-remaining100-completed-audit-post-capture-source-v2/CONTRACT.md',
 C/'hol-completed-audit-root-finalizer-independent-source-review-v2.json',
 C/'hol-completed-audit-root-finalizer-root-source-review-v2.json',
 C/'hol_remaining100_snapshot_v2.py',C/'linux_job.py',
 C/'persistent-string-promotion-launcher-root-source-review-v6.json',
 C/'persistent-string-promotion-launcher-independent-review-v6.json',
 E/'persistent-string-promotion-launcher-independent-v6/activation-conditions.json']
candidate_path=C/'persistent-string-promotion-recovery-source-candidate-v8.json'
candidate={'schema':'persistent_string_promotion_recovery_source_candidate_v8','scope':'narrow unactivated source generationV8; unchanged V7 evidence protocol',
 'source_plan':desc(plan_path),'guard':desc(guard),'outer':desc(outer),'helper':desc(HERE/'recovery_operational_v8.py'),
 'contract':desc(HERE/'CONTRACT.md'),'schemas':desc(HERE/'schemas.json'),'conservation':desc(HERE/'v6-conservation.json'),
 'accepted_design':{'path':'verification/cloud/persistent-string-promotion-recovery-transition-root-design-review-v1.json',
                    'sha256':'f349f89b31d5a6ea0a39be4d418c9b00c1cd560e1ba2e57f382301a6ac37b426'},
 'source_inputs':plan['source_inputs'],'additional_retained_source_controls':[desc(p) for p in source_extra],
 'final_checks':[desc(HERE/'attempt01/components.json'),desc(HERE/'attempt01/integration.json'),desc(HERE/'attempt01/parent-controls.json')],
 'final_collection':desc(HERE/'attempt01/tool-collection.json'),'component_checks':213,'integration_checks':98,
 'focused_parent_checks':24,'total_final_checks':335,'actual_guard_outer_capture_auditor_or_compiler_invoked':False,
 'actual_full_post_validator_run_by_author':False,'all_actual_anchors_null':True,'actual_anchors':plan['actual_anchors'],
 'failed_test_attempts_preserved_in_V7':True,'frozen_V7_counterexample_preserved_and_reproduced':True,'V8_failed_attempts':[],
 'source_review_pending':True,'root_source_review':None,'independent_source_review':None,'ready':False,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write(candidate_path,candidate)
members=set(p for p in HERE.rglob('*') if p.is_file())
# Preserve the complete immutable V7 author packet, including failed attempts.
old_manifest=json.loads((E/'persistent-string-promotion-recovery-gate-source-v7/manifest.json').read_bytes())
for row in old_manifest['files']:
 p=ROOT/row['path'];assert desc(p)==row;members.add(p)
members.update(Path(p) for p in plan['source_inputs']);members.update(source_extra);members.update([plan_path,guard,outer,candidate_path])
assert all(p.is_relative_to(ROOT) for p in members)
rows=[desc(p) for p in sorted(members)]
manifest=write(HERE/'manifest.json',{'schema':'persistent_string_promotion_recovery_source_manifest_v8',
 'source_only':True,'files':rows,'file_count':len(rows),'total_bytes':sum(r['bytes'] for r in rows),
 'includes_failed_and_superseded_history':True,'proof_acceptance':False,'full_port_complete':False})
freeze=write(HERE/'freeze.json',{'schema':'persistent_string_promotion_recovery_source_freeze_v8',
 'manifest':manifest,'candidate':desc(candidate_path),'file_count':len(rows),'total_bytes':sum(r['bytes'] for r in rows),
 'final_checks':335,'independent_source_review_pending':True,'execution_authorization':False,
 'proof_acceptance':False,'full_port_complete':False})
core=sorted(members|{HERE/'manifest.json',HERE/'freeze.json'})
file_list=write(HERE/'portable-files.json',{'schema':'persistent_string_promotion_v8_portable_file_list_v1',
 'files':[desc(p) for p in core],'file_count':len(core),'total_bytes':sum(p.stat().st_size for p in core),
 'self_index_controls_excluded_from_hash_list':['portable-files.json','portable-paths.nul','portable-index.json'],
 'proof_acceptance':False,'full_port_complete':False})
paths=core+[HERE/'portable-files.json',HERE/'portable-paths.nul',HERE/'portable-index.json']
payload=b''.join(str(p.relative_to(ROOT)).encode()+b'\x00' for p in sorted(paths))
with (HERE/'portable-paths.nul').open('xb') as stream:stream.write(payload)
index=write(HERE/'portable-index.json',{'schema':'persistent_string_promotion_v8_portable_index_v1','candidate':desc(candidate_path),
 'manifest':manifest,'freeze':freeze,'files':file_list,'nul_paths':desc(HERE/'portable-paths.nul'),
 'exact_stage_path_count':len(paths),'hashed_core_file_count':len(core),'hashed_core_bytes':sum(p.stat().st_size for p in core),
 'three_self_index_controls_explicitly_included_in_NUL_list':True,'git_staging_performed':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
for row in rows:
 p=ROOT/row['path'];assert desc(p)==row
print(json.dumps({'candidate':desc(candidate_path),'manifest':manifest,'freeze':freeze,'portable_index':index,
                  'file_count':len(rows),'stage_path_count':len(paths),'total_bytes':sum(r['bytes'] for r in rows),
                  'checks':335,'execution_authorization':False,'full_port_complete':False},sort_keys=True))
