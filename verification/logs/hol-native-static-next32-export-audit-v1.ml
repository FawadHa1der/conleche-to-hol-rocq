(* Exact original source arrays; no proof construction or new axiom. *)
open Hol_fast

let native_session_check_closed_state () =
  let actual = axioms () in
  if List.length actual <> 3 ||
     not (List.for_all (fun th -> hyp th = []) actual) ||
     not (List.for_all
       (fun expected -> List.exists (fun th -> aconv expected (concl th)) actual)
       Native_core_audit.native_core_expected_axioms)
  then failwith "NATIVE SESSION: unexpected axiom set";
  if not (List.for_all (fun th -> hyp th = []) (definitions ())) ||
     not (List.for_all (fun th -> hyp th = []) (basic_rewrites ()))
  then failwith "NATIVE SESSION: open definition or basic rewrite"

let native_static_next32_exports = List.concat [
  List.map (fun (name,th) -> ("Source_telescope_context." ^ name,th)) Source_telescope_context.source_telescope_context_theorems;
  List.map (fun (name,th) -> ("Source_parameter_specialization." ^ name,th)) Source_parameter_specialization.source_parameter_specialization_theorems;
  List.map (fun (name,th) -> ("Source_member_satisfaction." ^ name,th)) Source_member_satisfaction.source_member_satisfaction_theorems;
  List.map (fun (name,th) -> ("Source_member_context." ^ name,th)) Source_member_context.source_member_context_theorems;
  List.map (fun (name,th) -> ("Source_parameter_satisfaction." ^ name,th)) Source_parameter_satisfaction.source_parameter_satisfaction_theorems;
  List.map (fun (name,th) -> ("Source_block_satisfaction." ^ name,th)) Source_block_satisfaction.source_block_satisfaction_theorems;
  List.map (fun (name,th) -> ("Source_accepted_context." ^ name,th)) Source_accepted_context.source_accepted_context_theorems;
  List.map (fun (name,th) -> ("Source_former_results." ^ name,th)) Source_former_results.source_former_results_theorems;
  List.map (fun (name,th) -> ("Source_former_lookup." ^ name,th)) Source_former_lookup.source_former_lookup_theorems;
  List.map (fun (name,th) -> ("Source_former_opening." ^ name,th)) Source_former_opening.source_former_opening_theorems;
  List.map (fun (name,th) -> ("Source_accepted_candidate." ^ name,th)) Source_accepted_candidate.source_accepted_candidate_theorems;
  List.map (fun (name,th) -> ("Source_hole_assignments." ^ name,th)) Source_hole_assignments.source_hole_assignments_theorems;
  List.map (fun (name,th) -> ("Source_accepted_lfp." ^ name,th)) Source_accepted_lfp.source_accepted_lfp_theorems;
  List.map (fun (name,th) -> ("Source_curried_former." ^ name,th)) Source_curried_former.source_curried_former_theorems;
  List.map (fun (name,th) -> ("Source_checked_former." ^ name,th)) Source_checked_former.source_checked_former_theorems;
  List.map (fun (name,th) -> ("Source_named_former." ^ name,th)) Source_named_former.source_named_former_theorems;
  List.map (fun (name,th) -> ("Source_former_fold." ^ name,th)) Source_former_fold.source_former_fold_theorems;
  List.map (fun (name,th) -> ("Source_former_positions." ^ name,th)) Source_former_positions.source_former_positions_theorems;
  List.map (fun (name,th) -> ("Source_accepted_former_model." ^ name,th)) Source_accepted_former_model.source_accepted_former_model_theorems;
  List.map (fun (name,th) -> ("Source_former_values." ^ name,th)) Source_former_values.source_former_values_theorems;
  List.map (fun (name,th) -> ("Source_depth_shift." ^ name,th)) Source_depth_shift.source_depth_shift_theorems;
  List.map (fun (name,th) -> ("Source_depth_frames." ^ name,th)) Source_depth_frames.source_depth_frames_theorems;
  List.map (fun (name,th) -> ("Source_depth_gap." ^ name,th)) Source_depth_gap.source_depth_gap_theorems;
  List.map (fun (name,th) -> ("Source_shift_calls." ^ name,th)) Source_shift_calls.source_shift_calls_theorems;
  List.map (fun (name,th) -> ("Source_gap_operations." ^ name,th)) Source_gap_operations.source_gap_operations_theorems;
  List.map (fun (name,th) -> ("Source_domain_gaps." ^ name,th)) Source_domain_gaps.source_domain_gaps_theorems;
  List.map (fun (name,th) -> ("Source_nonrecursive_syntax." ^ name,th)) Source_nonrecursive_syntax.source_nonrecursive_syntax_theorems;
  List.map (fun (name,th) -> ("Source_nonrecursive_instantiation." ^ name,th)) Source_nonrecursive_instantiation.source_nonrecursive_instantiation_theorems;
  List.map (fun (name,th) -> ("Source_nonrecursive_replacement." ^ name,th)) Source_nonrecursive_replacement.source_nonrecursive_replacement_theorems;
  List.map (fun (name,th) -> ("Source_nonrecursive_crest." ^ name,th)) Source_nonrecursive_crest.source_nonrecursive_crest_theorems;
  List.map (fun (name,th) -> ("Source_ctor_output." ^ name,th)) Source_ctor_output.source_ctor_output_theorems;
  List.map (fun (name,th) -> ("Source_class_read." ^ name,th)) Source_class_read.source_class_read_theorems;
 ]
let () =
  let exports = native_static_next32_exports in
  if List.length exports <> 134 then failwith "NATIVE STATIC NEXT32: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 134
  then failwith "NATIVE STATIC NEXT32: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE STATIC NEXT32: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE STATIC NEXT32 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE STATIC NEXT32 EXPORT AUDIT PASS] closed_exports=134 exactly_three_source_axioms=true\n%!"
