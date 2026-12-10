"""Freeze inert metadata from finite repository sources; never follow descriptors."""
import ast
import hashlib
import json
import pathlib

ROOT=pathlib.Path(__file__).resolve().parents[4]
BASE=ROOT/'verification/cloud'
OUT=pathlib.Path(__file__).resolve().parent
PINNED={
 'persistent-string-promotion-launch-candidate-v4.json':'cf5d7d517447a7f2e63e0b3446723532b7d2fd57fff28f2ffdf34f1801f240e1',
 'persistent-string-promotion-launcher-candidate-v6.json':'05d2c445927b22f3e89b2cdd2d86f2598ca6d637ca2483edd8dad52c199ad9be',
 'evidence/launch-persistent-string-promotion-actual-v6.py':'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',
 'evidence/run-persistent-string-promotion-guard-v6.py':'0b82cb6077fcac3e02fab68fe303c076a98b8ddfc46c7648cf217c0a07831700',
 'persistent-string-promotion-launcher-root-source-review-v6.json':'517ffb72df4399fbb7f8408cc1af64e155c8cb0d4288be61a9108bef9097ae90',
 'persistent-string-promotion-guard-root-source-review-v6.json':'888c3516f2b7613871dfdf9e290638d9bbeabdd57e01020ff1cce1a4b345773e',
 'persistent-string-promotion-launch-root-source-review-v4.json':'fc74773ebb11f2ffbca037fb1e5690aed72c06d42ad7b64cbd496a0a54fe29f7',
 'persistent-string-promotion-launch-independent-review-v4.json':'05c4a8cb7e671d9117b4c4ac3e6209d815b4432ea7183883f1da7ab58f5b9bd8',
 'evidence/persistent-string-promotion-launch-source-v4/concrete-launch-recipe.json':'42fbe7be2f1d8affacf50dcadd743f3bf9c27c70f9b3f04cd08d9977e23a567f',
 'evidence/hol-remaining100-reconnect-v1/root-recovered-session.json':'d35e0aa7f00d6bd836e198d690e8d5e52d6a7ae5a7e1ff8493473bcac0576dea',
 'evidence/hol-remaining100-reconnect-v1/root-metadata-observation.json':'cec0c7461242808665040e1915bb6b6d54dcfb466746690beda5b4135339823b',
 'evidence/hol-remaining100-reconnect-v1/tool-recovery-observations.json':'b597595babb623ec5299c5572f1f1168b3bfed845bd0eb1cac09f6c9d6b2e356',
 'hol-remaining100-independent-recovery-review-v1.json':'3968fd9f323e7b720fae1d32cc341a150e184ad913ed716e9d23992432c1441b',
 'evidence/hol-remaining100-reconnect-v1/fresh-root-absence.json':'5ea9a8567c8e45997e2697aa86482a8c21b60deecbe7030ee347142c8b013f8b',
 'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json':'24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6',
 'hol-remaining100-completed-audit-launch-recipe-v2.json':'44cbe0a3ea1437532fb717b9ca4009dedb4fd7060fd21fefbf5e805d149cbd72',
 'evidence/guard-hol-remaining100-completed-audit-v2.py':'d7bbef9e4bb2f28865fe20d1081187117dbe7e9d94c8620050d759af1115a3b1',
 'hol-remaining100-completed-audit-source-candidate-v2.json':'1cae377acb21351f8b5881487b2121e10c165512cea3f21c59a6e9bf22d8c312',
 'review_hol_remaining100_v3.py':'20689f1ac7506fbc8303c5910b103dd73315da8946b51ef9cfd882e8378d5c69',
}
EXTRA=['PERSISTENT_STRING_PROMOTION_LAUNCH_V4_SCOPE.md','PERSISTENT_STRING_PROMOTION_OUTER_V6_SCOPE.md',
       'PERSISTENT_STRING_PROMOTION_GUARD_V6_SCOPE.md',
       'evidence/persistent-string-promotion-launch-source-v4/original583-reuse-derivation.json']
buffers={}
for rel,expected in PINNED.items():
    data=(BASE/rel).read_bytes()
    assert hashlib.sha256(data).hexdigest()==expected, rel
    buffers[str(BASE/rel)]=data
for rel in EXTRA:
    buffers[str(BASE/rel)]=(BASE/rel).read_bytes()
ops=ROOT/'rocq/AguaLArenaTypedNamePersistentOps.v'
buffers[str(ops)]=ops.read_bytes()
assert hashlib.sha256(buffers[str(ops)]).hexdigest()=='7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349'
def get(rel):return json.loads(buffers[str(BASE/rel)])
def ref(rel):return dict(path=str(BASE/rel),sha256=hashlib.sha256(buffers[str(BASE/rel)]).hexdigest())
recipe=get('persistent-string-promotion-launch-candidate-v4.json')
outer=get('persistent-string-promotion-launcher-candidate-v6.json')
recovery=get('evidence/hol-remaining100-reconnect-v1/root-recovered-session.json')
metadata=get('evidence/hol-remaining100-reconnect-v1/root-metadata-observation.json')
lower=get('evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json')
absence=get('evidence/hol-remaining100-reconnect-v1/fresh-root-absence.json')
assert recovery['session_id']==42729 and recovery['admission_scope']=='independent_read_only_completed_auditor_only'
assert recovery['direct_tool_terminal_collected'] is False and recovery['parent_exit_reobserved'] is False
rows=metadata['ordered_command_receipts']
assert len(rows)==106 and recovery['receipt_refs']==[dict(path=r['path'],sha256=r['sha256']) for r in rows]
assert all(r['exit_code']==0 and r['status']=='command_passed_not_proof_accepted' for r in rows)
assert len(lower['command_receipts'])==8
assert all(any(all(r[k]==v for k,v in old.items()) for r in rows) for old in lower['command_receipts'])
recovered_ids={r['leader']['pid'] for r in rows}
historical=[g for g in absence['leaders'] if g['pid'] not in recovered_ids]
assert len(historical)==124 and len(absence['leaders'])==230 and len(recovered_ids)==106
assert set(recovery['all_known_launcher_pids'])==set(absence['all_known_launcher_pids']) and len(recovery['all_known_launcher_pids'])==8
assert (recipe['source_modules'],recipe['import_edges'],len(recipe['targets']),recipe['expected_reuse'],recipe['expected_compile'])==(694,6675,8,577,117)
assert recipe['resource_contract']==outer['resource_contract']
assert (outer['minimum_headroom_bytes'],outer['minimum_free_disk_bytes'])==(11*2**30,4*2**30)
assert recipe['fresh_compile_policy']['baseline_modules']==114 and recipe['fresh_compile_policy']['exact_source_exception_modules']==3
assert set(recipe['fresh_compile_policy']['exceptions'])=={'AguaLTypedNameStringInternModel','AguaLTypedNameStringInternPush','AguaLTypedNameStringInternSlices'}
for p,data in buffers.items():assert pathlib.Path(p).read_bytes()==data,p
pins={p:hashlib.sha256(data).hexdigest() for p,data in sorted(buffers.items())}
def save(name,value):
    with (OUT/name).open('x') as f:json.dump(value,f,sort_keys=True,indent=2);f.write('\n')
ast_pins={}
for rel,exclude in [('evidence/launch-persistent-string-promotion-actual-v6.py',{'root_scheduling_gate','main'}),
                    ('evidence/run-persistent-string-promotion-guard-v6.py',{'main'})]:
    tree=ast.parse(buffers[str(BASE/rel)])
    ast_pins[rel]={n.name:hashlib.sha256(ast.dump(n,include_attributes=False).encode()).hexdigest()
                   for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) and n.name not in exclude}
save('source-input-pins.json',{'schema':'source_only_transition_input_pins_v1','checked_inputs':pins,
      'all_inputs_reread_unchanged':True,'external_descriptors_followed':False,'original_receipts_read':False,
      'resource_process_lock_archive_or_binary_read':False,'proof_acceptance':False,'full_port_complete':False})
save('unchanged-function-ast-contract.json',{'schema':'proposed_v7_unchanged_function_ast_contract_v1',
      'status':'design_only_future_v7_not_written','function_ast_sha256':ast_pins,
      'requires_independent_source_delta_review_for_main_and_new_scheduling_predicate':True,
      'proof_acceptance':False,'full_port_complete':False})
candidate={'schema':'persistent_string_promotion_recovery_transition_design_v1','status':'inert_source_design_only',
 'implementation_version_proposed':'V7','source_recipe':ref('persistent-string-promotion-launch-candidate-v4.json'),
 'source_outer_v6':ref('evidence/launch-persistent-string-promotion-actual-v6.py'),
 'source_guard_v6':ref('evidence/run-persistent-string-promotion-guard-v6.py'),
 'recovery_certificate':ref('evidence/hol-remaining100-reconnect-v1/root-recovered-session.json'),
 'completed_auditor_source_recipe':ref('hol-remaining100-completed-audit-launch-recipe-v2.json'),
 'completed_auditor_source_guard':ref('evidence/guard-hol-remaining100-completed-audit-v2.py'),
 'historical_groups':124,'recovered_command_receipts':106,'known_recovered_lower_bound':8,
 'recovered_plus_historical_groups':230,'known_old_control_pids':recovery['all_known_launcher_pids'],
 'required_future_group_union':'124 historical + 106 immutable recovered + actual auditor + every later actual/preservation group',
 'recovery_scope':'independent_read_only_completed_auditor_only','lost_old_collection_remains_explicit':True,
 'direct_tool_terminal_collected':False,'parent_exit_reobserved':False,
 'source_modules':694,'import_edges':6675,'targets':8,'original583_reuse':577,'fresh_compile':117,
 'persistent_ops_sha256':pins[str(ops)],'minimum_headroom_bytes':11*2**30,'minimum_free_disk_bytes':4*2**30,
 'exact_selected_exceptions':sorted(recipe['fresh_compile_policy']['exceptions']),
 'complete_resource_contract_must_remain_identical':True,'failed_output_reuse_allowed':False,
 'actual_bindings':{k:None for k in ['auditor_activation','auditor_session','auditor_receipt','auditor_report',
  'auditor_tool_terminal','auditor_post_terminal_absence','auditor_independent_review','root_terminal_disposition',
  'root_terminal_disposition_schema','later_actual_history','completed_preservation','new_root_serial_boundary',
  'independent_boundary_review','v7_implementation','v7_independent_source_review','v7_root_source_clearance',
  'resource_observation','root_one_shot_gate']},
 'actual_gate_created':False,'actual_job_started':False,'ready':False,'launchable':False,
 'compilation_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save('inert-candidate.json',candidate)
save('source-invariant-results.json',{'schema':'recovery_transition_source_invariants_v1',
 'status':'finite_repository_metadata_consistent','checked_inputs':len(pins),'recovered_rows':106,
 'known_eight_exact_subset':True,'historical_groups':124,'recovered_group_union':230,
 'recipe694_577reuse117fresh_preserved':True,'selected_original_exceptions':3,
 'V6_sources_unchanged':True,'original_descriptors_dereferenced':False,
 'actual_audit_report_verified':False,'actual_serial_boundary_verified':False,
 'compilation_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'status':'inert_design_packet_created','checked_repository_inputs':len(pins),
                  'future_actual_anchors_null':len(candidate['actual_bindings']),'actual_gate_created':False,
                  'compilation_authorized':False,'full_port_complete':False}))
