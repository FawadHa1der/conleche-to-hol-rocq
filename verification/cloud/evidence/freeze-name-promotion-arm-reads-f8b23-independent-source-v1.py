"""Freeze the independent B2/B3 source review; no proof/runtime operations."""
import hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'name-promotion-arm-reads-f8b23-independent-source-v1'
sha=lambda b:hashlib.sha256(b).hexdigest()
def row(p):
 b=p.read_bytes();return dict(path=str(p.relative_to(R)),sha256=sha(b),bytes=len(b))
def write(p,j):
 with p.open('x')as f:json.dump(j,f,indent=2,sort_keys=True);f.write('\n')
def verify(j):
 for name,x in j['checked_inputs'].items():
  p=Path(name);assert p.is_relative_to(R)and p.resolve()==p;s=p.stat()
  assert[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]==x['identity']
  b=p.read_bytes();assert len(b)==x['bytes']and sha(b)==x['sha256']
def main():
 checks_path=O/'checks.json';raw=checks_path.read_bytes()
 assert sha(raw)=='a53570477993ca99d3da1b4048d68de47f0619fdb7d71a88c2cb21cb0f402542'
 checks=json.loads(raw);verify(checks)
 groups={
  'AguaLArenaTypedNamePromotionChecked':['nPromoteFinish','nPromoteChecked','n_promote_zero'],
  'AguaLArenaTypedNamePromotionSuccess':['NPromotionPost','n_promote_checked_success'],
  'AguaLArenaTypedNamePromotionExtension':['NPromotionExtension','n_promotion_extension_trans','n_promotion_checked_state'],
  'AguaLArenaTypedNamePromotionMeaning':['n_promotion_rebuilt_anon','n_promotion_rebuilt_string','n_promotion_rebuilt_number'],
  'AguaLArenaNamePromotionMemoSound':['name_memo_sound_checked'],
  'AguaL':['evalE','setLoc','setLocs'],
  'AguaLArenaNamePromotionControl':['pnMemoValueExpr','pnOuterTail','PNCall'],
  'AguaLArenaNamePromotionReaderExpr':['pn_arm_checked_read'],
  'AguaLArenaTypedNamePromotionReaders':['name_arm_typed_read'],
  'AguaLArenaHandleFields':['handle_tier_bound'],
  'AguaLArenaNamePromotionMemoCalls':['pn_find_actual','pn_put_actual','NameMemoPutEffect'],
  'AguaLArenaMemoFindFunction':['memo_find_invoke'],
  'AguaLArenaMemoLayout':['memoValue']}
 anchors=[]
 for module,names in groups.items():
  p=R/'rocq'/(module+'.v');assert str(p)in checks['checked_inputs'];text=p.read_text()
  starts=list(re.finditer(r'(?m)^(?:Definition|Fixpoint|Theorem|Lemma|Record|Inductive|End|Print Assumptions)\s+([^\s:(]+)',text))
  for name in names:
   indices=[i for i,m in enumerate(starts)if m[1]==name];assert len(indices)==1,(module,name)
   i=indices[0];m=starts[i];end=starts[i+1].start()if i+1<len(starts)else len(text);span=text[m.start():end]
   anchors.append(dict(module=module,declaration=name,source=row(p),first_line=text[:m.start()].count('\n')+1,
    last_line=text[:end].count('\n'),text=span,span_sha256=sha(span.encode())))
 write(O/'source-anchors.json',dict(schema='name_promotion_arm_reads_f8b23_independent_anchors_v1',anchors=anchors,source_only=True))
 doc=C/'NAME_PROMOTION_ARM_READS_F8B23_INDEPENDENT_SOURCE_REVIEW_V1.md'
 review=dict(schema='name_promotion_arm_reads_f8b23_independent_source_review_v1',reviewer='/root/persistent_promotion',
  author_role_disjoint=True,status='source_clear_within_B2_B3_scope',blocking_findings=[],source_review_passed=True,
  document=row(doc),checks=row(checks_path),source_anchors=row(O/'source-anchors.json'),
  candidates=[row(R/'rocq/AguaLArenaTypedNamePromotionArm.v'),row(R/'rocq/AguaLArenaNamePromotionActualReads.v')],
  candidate_manifest=row(E/'name-promotion-arm-reads-f8b23-source-v1/manifest.json'),
  source_preparation=row(C/'name-promotion-arm-reads-f8b23-source-preparation-v1.json'),
  root_design=row(C/'name-promotion-actual-f8-root-design-review-v1.json'),
  independent_design=row(C/'name-promotion-actual-f8-independent-design-review-v1.json'),
  prior_B1_review=row(C/'name-promotion-interner-memo-f8b1-independent-source-review-v1.json'),
  complete_plan=row(C/'name-promotion-arm-reads-f8b23-linux-dependencies-v1.json'),
  complete_pins=row(C/'name-promotion-arm-reads-f8b23-linux-source-pins-v1.json'),
  checked_inputs=941,checked_files={p:x['sha256']for p,x in checks['checked_inputs'].items()},
  inherited_B1_review_inputs_unchanged=919,old_rows_preserved=872,new_rows=2,
  module_count=874,local_edges=8640,targets=39,source_lines=291,proof_scripts=10,frozen_declarations=12,
  independent_whole_target_closure_topology_imports_and_pins=True,negative_map_cases=6,
  generated_sources='Four exact retained repository snapshots; no live generated provenance path opened.',
  pure_arm_is_nonrecursive_factor_of_unchanged_F6=True,arm_performs_original_key_bind=False,
  arm_performs_original_key_probe_or_persistence_shortcut=False,
  outer_positive_fuel_miss_binds_original_key_exactly_once=True,
  anonymous_zero_remaining_fuel_permitted=True,outer_zero_before_persistence_unchanged=True,
  semantic_post_fields=['eleven_clause_WF','full_extension','numbers_fit','strings_valid','memo_soundness','live_result','persistent_result','canonical_meaning'],
  child_result_derived_from_existing_F6_success=True,
  checked_interner_and_child_extensions_composed=True,
  canonical_parent_meaning_transported_through_final_extension=True,
  immediate_parent_or_rebuilt_view_equality_assumed=False,
  initial_semantic_memo_soundness_explicit=True,final_semantic_endpoint_or_WF_assumed=False,
  physical_context_inferred_from_pure_post=False,
  memo_value_expression_uses_actual_checked_read=True,
  encoded_tier_test_uses_exact_bounded_tier_roundtrip=True,
  probe_model_derived_from_actual_memo_find_invoke=True,
  model_equation_transported_to_actual_setLocs_caller_heap=True,
  physical_memo_transported_to_assigned_put_caller=True,
  second_find_hit_and_miss_both_retained=True,first_probe_slot_reused=False,
  put_actual_receives_derived_current_memory_model=True,
  exact_bind_effect_and_frame_derived=True,put_caller_locals_are_assigned_state=True,
  local_events_do_not_claim_full_actual_promote_n_correspondence=True,
  B4_or_paired_actual_theorem_proved_here=False,F9_authorized=False,
  all_bound_sources_and_controls_rechecked_unchanged=True,old_sources_or_maps_edited=False,
  new_assumption_declaration_found=False,actual_assumption_audit=False,
  actual_compiler_coqdep_kernel_native_or_HOL=False,actual_runtime_artifact_prefix_or_process_read=False,
  archive_or_lock_action=False,proof_acceptance=False,runtime_acceptance=False,
  resource_acceptance=False,execution_authorization=False,full_port_complete=False,
  remaining=['Root source review','B4 physical/semantic interner context','Paired actual F7 composition and corollaries',
   'Fresh source revalidation, authoritative dependencies, compilation and recursive kernel/assumption audit when authorized',
   'F9 and remaining full end-to-end Rocq/HOL/x64 correspondence and final audit'])
 path=C/'name-promotion-arm-reads-f8b23-independent-source-review-v1.json';verify(checks);write(path,review)
 files=[path,doc,checks_path,O/'source-anchors.json',E/'review-name-promotion-arm-reads-f8b23-source-v1.py',Path(__file__).resolve()]
 manifest=dict(schema='name_promotion_arm_reads_f8b23_independent_manifest_v1',
  files={r['path']:{k:v for k,v in r.items()if k!='path'}for r in map(row,files)},file_count=len(files),
  input_count=941,source_only=True,proof_acceptance=False,execution_authorization=False,full_port_complete=False)
 write(O/'manifest.json',manifest);verify(checks)
 print(json.dumps(dict(review=row(path),manifest=row(O/'manifest.json'),document=row(doc),anchors=len(anchors)),indent=2))
if __name__=='__main__':main()
