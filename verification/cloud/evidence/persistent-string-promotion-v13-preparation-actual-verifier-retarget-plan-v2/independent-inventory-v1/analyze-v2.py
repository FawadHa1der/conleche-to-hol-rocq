"""Finite AST/metadata inventory only. No verifier, reader, or future-file execution/probe."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-v13-preparation-actual-verifier-source-v1'
D11=E/'persistent-string-promotion-boundary-selection-v11-draft';H10=E/'persistent-string-promotion-boundary-preparation-source-v10';L11=E/'persistent-string-promotion-boundary-preparation-root-launch-v11'
OUT=E/'persistent-string-promotion-v13-preparation-actual-verifier-retarget-plan-v2/independent-inventory-v1'
PINS={
 'source':{'path':str(OLD/'verifier.draft02.py'),'sha256':'fd55952c5cadab0c17c5a2a07a3cb162dbab505f56fca0394684a2e95c28e10d'},
 'manifest':{'path':str(OLD/'manifest.json'),'sha256':'46fb626d3fcfe09de887b34190073f840075f9c44f63a676514cb3f6d876aa0c'},
 'freeze':{'path':str(OLD/'freeze.json'),'sha256':'df817eaa632f2b11319530a3355e18e7cdb5fab28eada5590315b49220448d26'},
 'final_review':{'path':str(OLD/'final-review.json'),'sha256':'64bc1aaf956631851dbf77ed3343e2248e7e664f2c472f3d10af60d9323b0e66'},
 'actual_generation':{'path':str(D11/'capture-packet-generation-v1/source-generation.json'),'sha256':'5ec9fb0c1776e25c201eaa4f0ae91d3080469e67061a6b5ca1a9d20d98cce5e4'},
 'actual_capture_root':{'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),'sha256':'be96850c3850a5c91b6bf8fa8e3a14902fa175f8cd78e0134679fde1de6ef5df'},
 'actual_capture_peer':{'path':str(D11/'capture-concrete-independent-v1/review.json'),'sha256':'71263820c49e48ad42c427a972a4cbe401c437a8336d7e1f37f7d7f3cf7f6132'},
}
seen={}
def read(d):
 b=Path(d['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==d['sha256'],d['path'];assert d['path']not in seen or seen[d['path']]['sha256']==d['sha256'];seen[d['path']]={'sha256':d['sha256'],'bytes':len(b)};return b
raw=read(PINS['source']);t=ast.parse(raw);manifest=json.loads(read(PINS['manifest']));freeze=json.loads(read(PINS['freeze']));final=json.loads(read(PINS['final_review']))
assert freeze['manifest']==PINS['manifest'] and freeze['source']==PINS['source']
assert manifest['files'][PINS['source']['path']]==PINS['source']['sha256']
assert final['filesystem_reader_implemented']is False and final['full_future_actual_verify_called']is False
fp=OLD/'fixed-pins.json';fixed_file=json.loads(read({'path':str(fp),'sha256':manifest['files'][str(fp)]}))
contract=OLD/'READER_CONTRACT.md';read({'path':str(contract),'sha256':manifest['files'][str(contract)]})
fixed=ast.literal_eval(next(n.value for n in t.body if isinstance(n,ast.Assign)and any(isinstance(x,ast.Name)and x.id=='FIXED'for x in n.targets)));assert fixed==fixed_file and len(fixed)==18
current=json.loads(read(PINS['actual_generation']));capture_root=json.loads(read(PINS['actual_capture_root']));peer=json.loads(read(PINS['actual_capture_peer']));assert capture_root['independent_source_review']==PINS['actual_capture_peer']
assert peer['source_review_passed']is True and not peer['blocking_findings'] and len(peer['checked_files'])==10 and 'proposed_runtime_checked_files'not in peer
actual=dict(current['actual_placed_files']);params=current['conservation']['parameters']
for role in ('binding','selected_history'):actual[params[role]['path']]=params[role]
for d in actual.values():read(d)
actual[PINS['actual_capture_root']['path']]=PINS['actual_capture_root'];actual[PINS['actual_capture_peer']['path']]=PINS['actual_capture_peer']
assert len(actual)==10
changed=[];unchanged={}
for p,h in fixed.items():
 newp=p
 for old,new in [('/persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json','/persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json'),('/persistent-string-promotion-boundary-preparation-root-launch-v10/','/persistent-string-promotion-boundary-preparation-root-launch-v11/'),('/persistent-string-promotion-boundary-preparation-source-v9/','/persistent-string-promotion-boundary-preparation-source-v10/'),('/persistent-string-promotion-boundary-selection-v10-draft/','/persistent-string-promotion-boundary-selection-v11-draft/'),('/persistent-string-promotion-boundary-preparation-root-source-review-v9.json','/persistent-string-promotion-boundary-preparation-root-source-review-v10.json')]:
  if old in newp:newp=newp.replace(old,new)
 if p==str(C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v1.json'):
  changed.append({'old':{'path':p,'sha256':h},'new':{'path':None,'sha256':None},'status':'pending actual root-selected issuer-root path and SHA; no fallback','placement_or_future_path_observed':False});continue
 if newp==p:unchanged[p]=h;continue
 if newp in actual:new=actual[newp];status='actual source/metadata bytes reauthenticated';observed=True
 elif newp==str(L11/'confirm-preparation.py'):
  new={'path':newp,'sha256':current['actual_placed_files'][str(H10/'acceptance/confirm-preparation.candidate.py')]['sha256']};status='expected byte-identical dispatched candidate; placement not observed';observed=False
 elif newp==str(L11/'issue-request.py'):
  new={'path':newp,'sha256':'5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b'};status='root-provided held issuer candidate digest only; placement not observed';observed=False
 else:raise AssertionError(newp)
 changed.append({'old':{'path':p,'sha256':h},'new':new,'status':status,'placement_or_future_path_observed':observed})
assert len(unchanged)==5 and len(changed)==13 and sum(x['placement_or_future_path_observed']for x in changed)==10
assert len({x['new']['path']for x in changed if x['new']['path']is not None}|set(unchanged))==17
numerics=[]
for old,new,count in [(15714,15721,6),(15715,15722,2),(1879111469,1879160269,6)]:
 lines=[n.lineno for n in ast.walk(t)if isinstance(n,ast.Constant)and type(n.value)is int and n.value==old];assert len(lines)==count;numerics.append({'old':old,'new':new,'AST_literal_count':count,'source_lines':sorted(lines)})
labels={'complete15714 census':'complete15721 census','journal exact15714 rows':'journal exact15721 rows','complete15715 map adds exact history':'complete15722 map adds exact history'}
for label in labels:assert sum(isinstance(n,ast.Constant)and n.value==label for n in ast.walk(t))==1
schema_key=[n for n in ast.walk(t)if isinstance(n,ast.Constant)and n.value=='proposed_runtime_checked_files'];assert len(schema_key)==1 and schema_key[0].lineno==100
path_literals={
 'persistent-string-promotion-boundary-preparation-v10':'persistent-string-promotion-boundary-preparation-v11',
 'persistent-string-promotion-boundary-preparation-root-launch-v10':'persistent-string-promotion-boundary-preparation-root-launch-v11',
 'persistent-string-promotion-boundary-preparation-source-v9':'persistent-string-promotion-boundary-preparation-source-v10',
 'persistent-string-promotion-boundary-selection-v10-draft':'persistent-string-promotion-boundary-selection-v11-draft',
 'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json':'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json',
 'persistent-string-promotion-boundary-preparation-root-disposition-v10.json':'persistent-string-promotion-boundary-preparation-root-disposition-v11.json',
 'persistent-string-promotion-boundary-preparation-root-source-review-v9.json':'persistent-string-promotion-boundary-preparation-root-source-review-v10.json',
}
path_rows=[]
for old,new in path_literals.items():
 lines=[n.lineno for n in ast.walk(t)if isinstance(n,ast.Constant)and n.value==old];assert len(lines)==(1 if old in list(path_literals)[:4]else 2);path_rows.append({'old':old,'new':new,'AST_literal_count':len(lines),'source_lines':lines})
anchors={
 'root_acceptance':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v8.json'),
 'capture_collection':str(L11/'tool-terminal-collection.json'),'capture_outcome':str(E/'persistent-string-promotion-boundary-preparation-v11/outcome.json'),
 'confirmer_collection':str(L11/'acceptance-tool-terminal-collection.json'),'issuer_return':str(L11/'issue-tool-return.json'),'quiescence':str(L11/'writer-quiescence.json')}
big=[str(E/'persistent-string-promotion-boundary-preparation-v11'/x)for x in ('input-inventory.json','first-pass.jsonl','second-pass.jsonl')]+[str(E/'persistent-string-promotion-boundary-bindings-v10/preparation-result.json')]
report={
 'schema':'promotion_v13_retry_actual_verifier_independent_retarget_inventory_v1','source_only_analysis_passed':True,'old_source_authority':{k:PINS[k]for k in ('source','manifest','freeze','final_review')},
 'scope':'Finite retarget inventory only. No new verifier source generated or executed; no future issuer/confirmation/runtime path probed. Metadata reader remains unimplemented.',
 'fixed_pin_count_preserved':18,'unchanged_fixed_pins':unchanged,'fixed_pin_changes':changed,'fixed_partition':{'unchanged':5,'retargeted_actual_reauthenticated':10,'expected_but_unobserved_dispatch_copies':2,'unresolved_issuer_root':1},'new_fixed_map_ready':False,
 'top_level_path_assignments_changed':['A','L','H','S'],'unchanged_destination_D':str(E/'persistent-string-promotion-boundary-bindings-v10'),
 'non_FIXED_relative_path_literal_changes':path_rows,'numeric_literal_changes':numerics,'census_label_changes':labels,
 'approved_exact_schema_key_change':{'old':'proposed_runtime_checked_files','new':'checked_files','source_line':100,'AST_literal_count':1,'reason':'Actual frozen concrete peer exposes its exact map10 under checked_files. Root explicitly authorized this one-key retarget.','fallback_or_schema_guessing':False,'actual_peer':PINS['actual_capture_peer']},
 'AST_conservation_plan':{'replace_only_FIXED_assignment_value_plus_listed_constant_values':True,'do_not_change_logic_or_function_definitions':True,'preserve_all_bytes_outside_explicit_value_spans':True,'expected_changed_constants_outside_FIXED':28,'expected_FIXED_key_digest_changes_when_all_actual_pins_ready':26,'expected_total_literal_value_changes_when_complete':54,'unchanged_function_bodies':['descriptor','validate_parameters','metadata_domain'],'acceptance_domain_changes_only_three_relative_path_constants':True,'verify_changes_only14_numeric_literals3_path_literals3_labels1_schema_key':True,'do_not_global_replace_v10':True},
 'future_parameters':{'closed_fields':['schema','anchors','observed_big_bytes','execution_authorization','proof_acceptance','full_port_complete'],'schema_unchanged':'promotion_v13_preparation_actual_metadata_parameters_v1','six_required_actual_anchor_descriptors':{k:{'path':v,'sha256':None,'status':'requires actual retained artifact SHA'}for k,v in anchors.items()},'four_required_actual_observed_byte_lengths':{p:None for p in big},'actual_session_poll_count_chunk_exit_UTC_and_H_hash_not_forecast':True},
 'preserved_invariants':{'root_acceptance_map':'exact27+q distinct metadata paths; q authenticated full11 collections length','q_maximum':26,'q_bound_is_not_complete32_child_launch_admission':True,'expected_full_metadata_domain':'FIXED18 union anchors6 union acceptance27+q union resource-observation;37+q with distinct issuer-root path','default_leaf_max_bytes':16*2**20,'four_exact_observed_exception_max_bytes':32*2**20,'exact_key_domain_no_recursive_map_expansion':True,'capture_full11_validator_unchanged':True,'confirmer_full11_only_existing_default_json_stdout_specialization':True,'confirmer_eight_field_stdout_insertion_order_preserved':True,'closed24_actual_acceptance_and_closed15_prepared_schemas_unchanged':True,'nine_capture_argv_exact_loader_request_hash_join':True,'thirteen_jobs_704_leaders_68_controls_twelve_positive_sessions_one_null_unchanged':True,'both_full_journals_same_bytes_exact_N_rows_P_totals':True,'exact_H_addition_to_original_N_pins':True,'source_bootstrap_and_chronology_predicates_unchanged':True,'resource_min_available_11GiB_disk4GiB_unchanged':True,'no_new_process_absence_boundary_gate_compiler_proof_or_full_completion_authority':True},
 'filesystem_reader':{'implemented':False,'required_before_actual_verification':['authenticate actual capture collection anchor before deriving q','retain exactly metadata_domain once with fixed/anchor/actual acceptance hashes','regular single-link canonical metadata leaves; identity before/open/after','16MiB default and four exact observed32MiB exceptions','do not follow captured payload paths or arbitrary JSON maps','perform no verifier run until actual immutable complete metadata exists'],'source_verifier_retarget_does_not_supply_reader':True},
 'unresolved_before_frozen_retry_verifier':['actual selected issuer source placed and reauthenticated','actual dispatched confirmer copy placed and reauthenticated','actual issuer-root path and hash issued and bound','new source and manifest independently reviewed after exact retarget'],
 'observed_offline_analysis_inputs':dict(sorted(seen.items())),
 'actual_verifier_invoked':False,'filesystem_reader_invoked':False,'generated_source_or_consumer_or_provider_executed':False,'future_paths_probed':False,'actual_outputs_or_receipts_read':False,'new_verifier_source_written':False,'actual_request_or_acceptance_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
}
report['preserved_harness_failure']={'chunk_id':'7c0def','exit_code':1,'source':'analyze.py','reason':'Inspection assumed manifest.checked_files; the frozen manifest exact field is files. analyze-v2.py corrects those three manifest lookups only, plus this disclosure. No verifier was executed.'}
# Counts derive from four globals + six repeated relative paths +14 numeric +3 labels +1 key.
assert sum(x['AST_literal_count']for x in path_rows)+sum(x['AST_literal_count']for x in numerics)+len(labels)+1==28
p=OUT/'inventory.json';assert not p.exists();b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();p.write_bytes(b)
print(json.dumps({'inventory':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'fixed_partition':report['fixed_partition'],'non_FIXED_literal_changes':28,'total_expected_literal_changes':54,'filesystem_reader_implemented':False,'verifier_executed':False,'full_port_complete':False},sort_keys=True))
