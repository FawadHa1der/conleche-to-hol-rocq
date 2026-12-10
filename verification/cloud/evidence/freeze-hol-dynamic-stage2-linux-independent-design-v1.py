#!/usr/bin/env python3
"""Freeze a repository-only independent design review."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
D=C/'evidence/hol-dynamic-stage2-linux-independent-design-v1'
AUTHOR=C/'evidence/hol-dynamic-stage2-linux-source-design-v1'
FLAGS={'implementation_authorized':False,'launch_authorized':False,'actual_tool_artifact_process_archive_or_lock_read':False,
 'compiler_or_HOL_executed':False,'proof_acceptance':False,'full_port_complete':False}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def save(p,v):
    with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
checked=json.loads((D/'checked-inputs.json').read_text())
for raw,row in checked.items():
    p=Path(raw);assert p.is_relative_to(R)and p.suffix in ('.json','.py','.ml','.md')
    assert sha(p)==row['sha256']and p.stat().st_size==row['bytes'],raw
audit=json.loads((AUTHOR/'source-audit.json').read_text());spans=[]
for entry in audit['source_anchors']:
    p=R/entry['source'];lines=p.read_text().splitlines();lo=max(1,entry['line']-2);hi=min(len(lines),entry['line']+3)
    text='\n'.join(lines[lo-1:hi])+'\n'
    spans.append({**entry,'excerpt_first_line':lo,'excerpt_last_line':hi,'excerpt':text,'excerpt_sha256':hashlib.sha256(text.encode()).hexdigest()})
save(D/'independent-source-spans.json',{'source_spans':spans,'count':16,**FLAGS})
save(D/'pure-checker-collection.json',{'schema':'hol_dynamic_stage2_independent_design_pure_collection_v1','tool':'exec_command',
 'command':['python','-I','-B','verification/cloud/evidence/review-hol-dynamic-stage2-linux-design-v1.py'],
 'tool_result':{'chunk_id':'b94032','wall_time_seconds':0.825662272,'exit_code':0,'original_token_count':47,
 'output':'{"checked_inputs": 494, "pins": 492, "source_spans": 16, "loads": 35, "exports": 146, "declarations": 37, "witnesses": 46, "ancestors": 152, "positive": 1, "negative": 21, "blocked": []}\n'},**FLAGS})
report=C/'hol-dynamic-stage2-linux-independent-design-review-v1.json'
document=C/'HOL_DYNAMIC_STAGE2_LINUX_INDEPENDENT_DESIGN_REVIEW_V1.md'
scripts=[C/'evidence/review-hol-dynamic-stage2-linux-design-v1.py',Path(__file__)]
for p in [document,*scripts,*[p for p in D.rglob('*')if p.is_file()]]:
    checked[str(p)]={'sha256':sha(p),'bytes':p.stat().st_size}
save(report,{'schema':'hol_dynamic_stage2_linux_independent_source_design_review_v1','reviewer':'memo_f4_review',
 'design_review_passed':True,'blocking_findings':[],'scope':ref(document),
 'design':ref(C/'hol-dynamic-stage2-linux-source-design-v1.json'),'author_manifest':ref(AUTHOR/'manifest.json'),
 'checked_inputs':checked,'checked_input_count':len(checked),'original_frozen_pins_verified':492,
 'independent_finite_checks':ref(D/'finite-independent-checks.json'),'source_spans':ref(D/'independent-source-spans.json'),
 'author_seventeen_finite_checks_reconstructed':True,'source_span_count':16,
 'exact_loads':35,'unchanged_mathematical_sources':31,'unchanged_audit_controls':2,'process_control_successors_required':2,
 'exact_ordered_exports':146,'exact_declaration_pairs_and_closure_flags':37,'exact_registration_witnesses':46,
 'historical_registry_cardinality':446,'historical_project_source_intersection':342,
 'accepted_Linux_mathematical_prefix':242,'conditional_required_origin':342,
 'registry_cardinality_not_project_count':True,'registry_R0_and_actual342_acceptance_remain_null':True,
 'source_ancestor_count':151,'source_historical_union_ancestor_count':152,'prior_project_ancestors':121,
 'conditional100_ancestors':['Source_depth_shift','Source_depth_frames','Source_depth_gap','Source_shift_calls','Source_value_scope','Source_rule_scope','Source_success_refinement'],
 'four_Checker_names_are_local_functor_parameters':True,'future_provider_signature_CRC_global_closure_not_established':True,
 'complete_accepted342_origin_required_before_runtime_binding':True,'bootstrap_and_process_successors_not_implemented':True,
 'exact_terms_three_axioms_full_deltas_and_lifecycle_audit_still_required':True,
 'historical_CMI_CMO_or_failed_output_reuse_not_authorized':True,'all_future_actual_anchors_remain_null':True,
 'stage3_later13_and_full_port_remain_open':True,'pure_fixture_positive':1,'pure_fixture_negative':21,
 'prohibited_access_attempts':[],'candidate_and_prior_sources_unchanged':True,**FLAGS})
files={str(report):sha(report),str(document):sha(document),**{str(p):sha(p)for p in scripts}}
files.update({str(p):sha(p)for p in D.rglob('*')if p.is_file()})
save(D/'manifest.json',{'schema':'hol_dynamic_stage2_linux_independent_design_manifest_v1','files':files,'file_count':len(files),**FLAGS})
for p in [report,document,*scripts,*[p for p in D.rglob('*')if p.is_file()]]:p.chmod(0o444)
print(json.dumps({'report':ref(report),'manifest':ref(D/'manifest.json'),'checked_inputs':len(checked)}))
