"""Freeze the source-only independent F8-B1 review; no actual proof action."""
import hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'name-promotion-interner-memo-f8b1-independent-source-v1'
sha=lambda b:hashlib.sha256(b).hexdigest()
def row(p):
 b=p.read_bytes();return {'path':str(p.relative_to(R)),'sha256':sha(b),'bytes':len(b)}
def write(p,j):
 with p.open('x')as f:json.dump(j,f,indent=2,sort_keys=True);f.write('\n')
def verify(j):
 for name,x in j['checked_inputs'].items():
  p=Path(name);assert p.is_relative_to(R)and p.resolve()==p;s=p.stat()
  assert[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]==x['identity']
  b=p.read_bytes();assert len(b)==x['bytes']and sha(b)==x['sha256']
def main():
 checks_path=O/'checks.json';raw=checks_path.read_bytes()
 assert sha(raw)=='e2ca5ee12d0994e1ea7589147f9326be8810ca86596de415be64f22ff6e55a86'
 checks=json.loads(raw);verify(checks)
 groups={
  'AguaLArenaPersistentAnonPromotion':['PersistentAnonPromotion','pi_nanon_persistent_success'],
  'AguaLArenaPersistentNumberPromotion':['PersistentNumberPromotion','pi_nnum_persistent_success'],
  'AguaLArenaPersistentStringPromotion':['PersistentStringPromotion','pi_nstr_persistent_success'],
  'AguaLArenaNameStringPromotionPreparation':['PiNStrPreparation'],
  'AguaLArenaNameStringPromotionBracket':['piNStrCleared','PiNStrBracket'],
  'AguaLTypedNameStringInternActual':['string_actual_typed'],
  'AguaLArenaNameReflag':['typed_name_stores_reflag','name_string_slices_reflag','string_query_reflag'],
  'AguaLArenaProtectedMemos':['MemoFrame'],
  'AguaLArenaNamePromotionMemoCodec':['namePromotionMemoSchema','NamePromotionMemoValue'],
  'AguaLArenaNamePromotionMemoPhysical':['NamePromotionMemoPhysical'],
  'AguaLArenaNamePromotionMemoFrames':['name_memo_constructor_frame','name_memo_reflag_frame','name_memo_copy_frame','name_memo_frame_trans','name_memo_physical_frame'],
  'AguaLArenaMemoFrameRelation':['memo_frame_relation']}
 anchors=[]
 for module,names in groups.items():
  p=R/'rocq'/(module+'.v');assert str(p)in checks['checked_inputs'];b=p.read_bytes();text=b.decode()
  starts=list(re.finditer(r'(?m)^(?:Definition|Theorem|Lemma|Record|Inductive|End|Print Assumptions)\s+([^\s:(]+)',text))
  for name in names:
   hits=[i for i,m in enumerate(starts)if m[1]==name];assert len(hits)==1,(module,name)
   i=hits[0];m=starts[i];end=starts[i+1].start()if i+1<len(starts)else len(text);span=text[m.start():end]
   anchors.append(dict(module=module,declaration=name,source=row(p),first_line=text[:m.start()].count('\n')+1,
    last_line=text[:end].count('\n'),text=span,span_sha256=sha(span.encode())))
 write(O/'source-anchors.json',dict(schema='name_promotion_interner_memo_f8b1_independent_anchors_v1',anchors=anchors,source_only=True))
 doc=C/'NAME_PROMOTION_INTERNER_MEMO_F8B1_INDEPENDENT_SOURCE_REVIEW_V1.md'
 review=dict(schema='name_promotion_interner_memo_f8b1_independent_source_review_v1',reviewer='/root/persistent_promotion',
  author_role_disjoint=True,status='source_clear_within_B1_scope',blocking_findings=[],source_review_passed=True,
  document=row(doc),checks=row(checks_path),source_anchors=row(O/'source-anchors.json'),
  candidate=row(R/'rocq/AguaLArenaNamePromotionInternerMemo.v'),
  candidate_manifest=row(E/'name-promotion-interner-memo-f8b1-source-v1/manifest.json'),
  source_preparation=row(C/'name-promotion-interner-memo-f8b1-source-preparation-v1.json'),
  root_design=row(C/'name-promotion-actual-f8-root-design-review-v1.json'),
  independent_design=row(C/'name-promotion-actual-f8-independent-design-review-v1.json'),
  complete_plan=row(C/'name-promotion-interner-memo-f8b1-linux-dependencies-v1.json'),
  complete_pins=row(C/'name-promotion-interner-memo-f8b1-linux-source-pins-v1.json'),
  checked_inputs=919,checked_files={p:x['sha256']for p,x in checks['checked_inputs'].items()},
  module_count=872,local_edges=8601,targets=37,new_source_lines=184,new_proof_scripts=3,
  old_unchanged_rows=870,old_repaired_rows=1,new_rows=1,
  old_row_change='Only approved PersistentOps805e-to-7c source hash; old source maps remain historical.',
  generated_source_reads='Four retained repository snapshots only; plan provenance labels not opened.',
  whole_target_closure_topology_imports_and_pins_independently_reconstructed=True,
  root_design_bound_inputs=73,parser_and_map_positive_cases=3,parser_and_map_refusal_cases=11,
  actual_success_is_public_execution_premise=True,initial_physical_memo_explicit=True,
  initially_represented_memo_may_be_nonempty=True,
  final_frame_or_WF_or_selected_endpoint_or_recursive_result_premise=False,
  existing_success_records_and_statements_unchanged=True,
  memo_frame_conjuncts=['array146_words','control140_read','control_array_length'],
  physical_representation_transported_by_existing_complete_relation_lemma=True,
  anon_and_number_frame_chain=['clear_original','actual_constructor_frame','restore_arbitrary_saved_word'],
  string_frame_chain=['actual_copy_preparation','clear_ready','same_actual_cleared_intern_nstr','restore_arbitrary_saved_word'],
  string_cleared_context_is_physical_only=True,off_image_promotion_WF_assumed=False,
  string_actual_typed_called_with_same_fuel_state_return_list_and_interAfter=True,
  fresh_observed_typed_witnesses_used_to_replace_original_record=False,
  witness_equality_unneeded_because_only_physical_frame_consumed=True,
  raw_scratch_bytes_or_other_memo_frame_claimed=False,
  semantic_memo_soundness_after_append_proved_here=False,
  B2_B3_B4_or_paired_recursive_actual_theorem_proved_here=False,F9_authorized=False,
  all_bound_sources_and_controls_rechecked_unchanged=True,old_maps_edited=False,
  new_assumption_declaration_found=False,actual_Print_Assumptions_audit=False,
  actual_compiler_coqdep_kernel_native_or_HOL=False,actual_artifact_runtime_prefix_or_process_read=False,
  archive_or_lock_action=False,proof_acceptance=False,runtime_acceptance=False,
  resource_acceptance=False,execution_authorization=False,full_port_complete=False,
  remaining=['Root source review','Authoritative dependency analysis and fresh compilation when separately authorized',
   'Recursive kernel and assumption audit','B2/B3/B4 and paired actual theorem under existing design gates',
   'F9, full four-store and end-to-end native/HOL/x64 correspondence and final audit'])
 path=C/'name-promotion-interner-memo-f8b1-independent-source-review-v1.json';verify(checks);write(path,review)
 files=[path,doc,checks_path,O/'source-anchors.json',E/'review-name-promotion-interner-memo-f8b1-source-v1.py',Path(__file__).resolve()]
 manifest=dict(schema='name_promotion_interner_memo_f8b1_independent_manifest_v1',
  files={r['path']:{k:v for k,v in r.items()if k!='path'}for r in map(row,files)},file_count=len(files),
  input_count=919,source_only=True,proof_acceptance=False,execution_authorization=False,full_port_complete=False)
 write(O/'manifest.json',manifest);verify(checks)
 print(json.dumps(dict(review=row(path),manifest=row(O/'manifest.json'),document=row(doc),anchors=len(anchors)),indent=2))
if __name__=='__main__':main()
