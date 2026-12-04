#!/usr/bin/env python3
"""Freeze independent source review without proof or runtime operations."""
import hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
D=C/'evidence/name-promotion-actual-post-events-f8-independent-v1'
FLAGS={'actual_proof_execution':False,'actual_coqdep_compiler_kernel_native_process_or_lock':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def save(p,v):
    with p.open('x')as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
checked=json.loads((D/'checked-inputs.json').read_text())
for p,digest in checked.items():assert Path(p).is_relative_to(R)and sha(p)==digest,p
extra=[C/'NAME_PROMOTION_ACTUAL_F8_DESIGN_V1.md',C/'NAME_PROMOTION_ACTUAL_F8_INDEPENDENT_DESIGN_REVIEW_V1.md',
 C/'NAME_PROMOTION_ACTUAL_CONTEXT_F8B4_INDEPENDENT_SOURCE_REVIEW_V1.md',
 C/'NAME_PROMOTION_ARM_READS_F8B23_INDEPENDENT_SOURCE_REVIEW_V1.md',
 C/'name-promotion-actual-context-f8b4-root-source-review-v1.json',
 C/'name-promotion-arm-reads-f8b23-root-source-review-v1.json',C/'name-promotion-actual-f8-root-design-review-v1.json']
for p in extra:checked[str(p)]=sha(p)
support={
 'AguaLArenaNamePromotionActualContext':['PNContext','PNCode','PNInternerPost'],
 'AguaLArenaTypedNamePromotionSuccess':['NPromotionPost','n_promote_checked_success'],
 'AguaLArenaTypedNamePromotionArm':['n_promote_arm_checked_success'],
 'AguaLArenaTypedNamePromotionExtension':['NPromotionExtension'],
 'AguaLArenaNamePromotionActualReads':['pn_heap_set_locs','pn_arm_ready_fields','pn_find_assignment_model','pn_put_after_assigned_probe'],
 'AguaLArenaNamePromotionMemoCalls':['NameMemoPutEffect','name_memo_put_effect_frame','pn_put_actual'],
 'AguaLArenaNamePromotionMemoFrames':['name_memo_pool_fields','name_memo_name_stores','name_memo_name_slices','name_memo_pool_keep','name_memo_pool_ok'],
 'AguaLArenaPoolGrow0':['slkeep_refl','slkeep_trans'],
 'AguaLArenaNamePromotionArmTrace':['PNAnonPath','PNStringPath','PNNumberPath','PNArmPath'],
 'AguaLArenaNamePromotionSavedCalls':['pn_string_saved_calls','pn_number_saved_calls'],
 'AguaLArenaNamePromotionReaderExpr':['pn_arm_handle_expr_reads','pn_arm_string_expr_reads','pn_arm_number_expr_reads']}
spans={}
for module,names in support.items():
    p=R/'rocq'/(module+'.v');text=p.read_text();checked[str(p)]=sha(p)
    for name in names:
        start=re.search(r'(?m)^(?:Lemma|Theorem|Record|Definition) '+name+r'\b',text).start()
        following=re.search(r'(?m)^(?:Lemma|Theorem|Record|Definition|Local|End|Print) ',text[start+1:])
        end=start+1+following.start()if following else len(text)
        chunk=text[start:end].rstrip()
        spans[module+'.'+name]={'path':str(p),'first_line':text.count('\n',0,start)+1,
          'last_line':text.count('\n',0,start+len(chunk))+1,'sha256':hashlib.sha256(chunk.encode()).hexdigest(),'text':chunk}
save(D/'support-source-excerpts.json',spans)
save(D/'successful-pure-checker-collection.json',{'schema':'name_promotion_f8_independent_source_checker_collection_v1',
 'tool':'exec_command','command':['python','-I','-B','verification/cloud/evidence/review-name-promotion-actual-post-events-f8-v1.py'],
 'tool_result':{'chunk_id':'daeea1','wall_time_seconds':0.840471584,'exit_code':0,'original_token_count':31,
 'output':'{"modules": 877, "edges": 8743, "proof_scripts": 12, "checked_inputs": 913, "positive": 2, "negative": 16, "blocked": []}\n'},**FLAGS})
report=C/'name-promotion-actual-post-events-f8-independent-source-review-v1.json'
narrative=C/'NAME_PROMOTION_ACTUAL_POST_EVENTS_F8_INDEPENDENT_REVIEW_V1.md'
scripts=[C/'evidence/review-name-promotion-actual-post-events-f8-v1.py',Path(__file__)]
for p in [narrative,*scripts,*[p for p in D.rglob('*')if p.is_file()]]:checked[str(p)]=sha(p)
save(report,{'schema':'name_promotion_actual_post_events_f8_independent_source_review_v1','reviewer':'memo_f4_review',
 'source_review_passed':True,'blocking_findings':[],'review_scope':ref(narrative),
 'checked_files':checked,'checked_input_count':len(checked),'source_spans':ref(D/'statement-and-proof-spans.json'),
 'support_spans':ref(D/'support-source-excerpts.json'),'pure_checks':ref(D/'map-and-lexical-checks.json'),
 'source_candidates':[ref(R/'rocq/AguaLArenaNamePromotionActualPost.v'),ref(R/'rocq/AguaLArenaNamePromotionActualEvents.v')],
 'source_manifests':[ref(C/'evidence/name-promotion-actual-post-f8-source-v1/manifest.json'),ref(C/'evidence/name-promotion-actual-events-f8-source-v1/manifest.json')],
 'module_counts':[875,876,877],'local_edges':8743,'new_source_lines':284,'new_proof_scripts':12,
 'all_previous_rows_order_targets_exactly_preserved':True,'current_PersistentOps_sha256':'7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349',
 'exact_approved_nine_field_PNActualPost':True,'PNPhysical_only_intermediate_no_recursive_endpoint_theorem_claim':True,
 'checked_computation_constructors_do_not_claim_actual_correspondence':True,
 'assigned_second_probe_model_hit_miss_and_growth_write_frames_derived':True,
 'final_locals_of_put_relative_to_actual_assigned_probe_state':True,
 'constructor_dispatch_and_actual_ready_heap_locals_derived':True,
 'saved_string_query_only_on_original_heap_and_child_preservation_remains_obligation':True,
 'exact_number_word_and_natural_roundtrip_retained':True,'child_semantics_not_assumed':True,
 'all_twelve_Print_Assumptions_declarations_present_not_executed':True,
 'four_generated_sources_read_only_as_repository_snapshots':True,
 'author_delimiter_diagnostic_preserved':ref(D/'preserved-development-delimiter-diagnostic-v1.json'),
 'reviewer_initial_harness_syntax_failure_preserved':ref(D/'harness-attempt01-failure.json'),
 'final_pure_checker_exit_zero':True,'positive_pure_fixtures':2,'negative_pure_fixtures':16,
 'actual_Rocq_elaboration_or_kernel_acceptance_established':False,
 'actual_recursive_F8_capstone_established':False,'F9_four_store_totality_or_final_audit_established':False,
 'candidate_and_prior_sources_or_maps_changed':False,**FLAGS})
files={str(report):sha(report),str(narrative):sha(narrative),**{str(p):sha(p)for p in scripts}}
files.update({str(p):sha(p)for p in D.rglob('*')if p.is_file()})
save(D/'manifest.json',{'schema':'name_promotion_actual_post_events_f8_independent_review_manifest_v1','file_count':len(files),'files':files,**FLAGS})
for p in [report,narrative,*scripts,*[p for p in D.rglob('*')if p.is_file()]]:p.chmod(0o444)
print(json.dumps({'report':ref(report),'manifest':ref(D/'manifest.json'),'checked_inputs':len(checked),'support_spans':len(spans)}))
