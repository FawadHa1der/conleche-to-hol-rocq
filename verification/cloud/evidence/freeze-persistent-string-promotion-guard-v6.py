#!/usr/bin/env python3
"""Repository-only source freeze; no launcher or guard execution."""
import ast, hashlib, json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
D=C/'evidence/persistent-string-promotion-guard-source-v6'
GUARD=C/'evidence/run-persistent-string-promotion-guard-v6.py'
HARNESS=C/'evidence/test-persistent-string-promotion-guard-v6.py'
FLAGS={'actual_job_started':False,'execution_authorization':False,'actual_guard_invoked':False,
 'actual_runtime_or_origin_inspected':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def save(p,value):
    with p.open('x')as f:json.dump(value,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
anchors={
 C/'evidence/launch-persistent-string-promotion-actual-v6.py':'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',
 C/'persistent-string-promotion-launcher-candidate-v6.json':'05d2c445927b22f3e89b2cdd2d86f2598ca6d637ca2483edd8dad52c199ad9be',
 C/'persistent-string-promotion-launcher-root-source-review-v6.json':'517ffb72df4399fbb7f8408cc1af64e155c8cb0d4288be61a9108bef9097ae90',
 C/'persistent-string-promotion-launcher-independent-review-v6.json':'3977f39a930481b9d933d0fc23688263fa31d45f23447e5b0f8ff248c6ea0ad3',
 C/'evidence/persistent-string-promotion-launcher-independent-v6/activation-conditions.json':'6b962cb2a2b7159d83135352e4c33773ad109281e75119537893eaf8f300d5ff',
 C/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json':'24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6',
 C/'hol_remaining100_snapshot_v2.py':'33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa',
 C/'linux_job.py':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
for p,digest in anchors.items():assert sha(p)==digest,p
plan=json.loads((C/'persistent-string-promotion-launcher-candidate-v6.json').read_text())
review=json.loads((C/'persistent-string-promotion-launcher-root-source-review-v6.json').read_text())
for p,digest in review['checked_files'].items():
    path=Path(p);assert path.is_relative_to(C)and path.suffix not in ('.gz','.tar','.vo','.so','.a')
    assert sha(path)==digest,p;anchors[path]=digest
for key in ['recipe','root_recipe_review','independent_recipe_review','concrete_recipe']:
    row=plan[key];assert sha(row['path'])==row['sha256'];anchors[Path(row['path'])]=row['sha256']
recipe_review=json.loads(Path(plan['root_recipe_review']['path']).read_text())
assert recipe_review['checked_inputs']==len(recipe_review['checked_files'])==986
external=[{'path':p,'sha256':digest}for p,digest in recipe_review['checked_files'].items()if not Path(p).is_relative_to(C.parent.parent)]
assert len(external)==3 and all(Path(row['path']).suffix=='.v'for row in external)
result=json.loads((D/'final-pure-tests/result.json').read_text())
assert (result['positive'],result['negative'],result['synthetic_full_main_file_count'])==(5,212,1051)
assert result['guard_sha256']==sha(GUARD)and result['harness_sha256']==sha(HARNESS)
save(D/'final-pure-collection.json',{'schema':'persistent_string_promotion_guard_final_pure_collection_v1',
 'command':['python','-I','-B','verification/cloud/evidence/test-persistent-string-promotion-guard-v6.py'],
 'initial_tool_result':{'chunk_id':'e68eb0','wall_time_seconds':1.000747759,'session_id':72887,'original_token_count':0,'output':''},
 'terminal_collection':{'tool':'write_stdin','arguments':{'session_id':72887,'chars':'','yield_time_ms':1000,'max_output_tokens':4000},
 'tool_result':{'chunk_id':'e315c6','wall_time_seconds':0.000028266,'exit_code':0,'original_token_count':40,
 'output':'{"positive": 5, "negative": 212, "synthetic_full_main_file_count": 1051, "guard_sha256": "0b82cb6077fcac3e02fab68fe303c076a98b8ddfc46c7648cf217c0a07831700"}\n'}},**FLAGS})
save(D/'static-bindings.json',{'schema':'persistent_string_promotion_guard_static_bindings_v6',
 'checked_repository_metadata_and_source':{str(p):digest for p,digest in anchors.items()},
 'recipe_source_map_entries':986,'original_generated_source_descriptors_unopened':external,
 'actual_receipts_not_opened':True,'original_interpreter_not_opened':True,
 'frozen_launcher_plan_recipe_unchanged':True,'all_runtime_inputs_in_tests_synthetic':True,**FLAGS})
candidate=C/'persistent-string-promotion-guard-candidate-v6.json'
save(candidate,{'schema':'persistent_string_promotion_external_guard_candidate_v6','status':'source_only_pending_independent_and_root_review',
 'guard':ref(GUARD),'launcher':ref(C/'evidence/launch-persistent-string-promotion-actual-v6.py'),
 'plan':ref(C/'persistent-string-promotion-launcher-candidate-v6.json'),
 'outer_root_review':ref(C/'persistent-string-promotion-launcher-root-source-review-v6.json'),
 'outer_independent_review':ref(C/'persistent-string-promotion-launcher-independent-review-v6.json'),
 'activation_conditions':ref(C/'evidence/persistent-string-promotion-launcher-independent-v6/activation-conditions.json'),
 'known_partial_lower_bound':ref(C/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json'),
 'scope':ref(C/'PERSISTENT_STRING_PROMOTION_GUARD_V6_SCOPE.md'),'tests':ref(D/'final-pure-tests/result.json'),
 'test_harness':ref(HARNESS),'static_bindings':ref(D/'static-bindings.json'),
 'selected_python':plan['preimport_root_guard_contract']['python_historical_identity'],
 'invocation_template':[plan['preimport_root_guard_contract']['python_historical_identity']['resolved_path'],'-I','-B',str(GUARD),
     {'requires':'future canonical root one-shot gate path'},{'requires':'future exact root gate SHA256'}],
 'actual_gate_path':None,'actual_gate_sha256':None,'actual_guard_root_clearance':None,
 'same_checked_buffer_launcher_and_helpers':True,'preexisting_runtime_helpers_refused':True,
 'source_pins_before_any_helper_or_launcher_dispatch':True,'recipe_source_pin_count':986,
 'known_eight_receipt_descriptors_and_metadata_independently_required':True,
 'actual_command_count_matches_complete_receipt_list_required':True,'actual42729_zero_command_branch_forbidden':True,
 'full_terminal_history_and_latest_absence_still_required_by_immutable_outer':True,
 'root_complete_all_intervening_jobs_attestation_required':True,'future_receipt_and_terminal_anchors_not_invented':True,
 'resource_origin_and_proof_contracts_unchanged':True,'author_pure_cases':{'positive':5,'negative':212},
 'actual_guard_source_must_be_verified_before_future_invocation':True,**FLAGS})
paths=[GUARD,HARNESS,Path(__file__),candidate,C/'PERSISTENT_STRING_PROMOTION_GUARD_V6_SCOPE.md',*anchors]
paths.extend(p for p in D.rglob('*')if p.is_file())
files={str(p):sha(p)for p in paths}
save(D/'manifest.json',{'schema':'persistent_string_promotion_guard_source_manifest_v6','file_count':len(files),'files':files,**FLAGS})
save(D/'source-freeze.json',{'schema':'persistent_string_promotion_guard_source_freeze_v6','guard':ref(GUARD),'candidate':ref(candidate),
 'manifest':ref(D/'manifest.json'),'tests':ref(D/'final-pure-tests/result.json'),'scope':'Source-only candidate; separate peer/root guard review and future actual gate still required.',**FLAGS})
for p in [GUARD,HARNESS,Path(__file__),candidate,C/'PERSISTENT_STRING_PROMOTION_GUARD_V6_SCOPE.md',*[p for p in D.rglob('*')if p.is_file()]]:p.chmod(0o444)
print(json.dumps({'candidate':ref(candidate),'manifest':ref(D/'manifest.json'),'freeze':ref(D/'source-freeze.json'),'guard':ref(GUARD),'references':len(files)}))
