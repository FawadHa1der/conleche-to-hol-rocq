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

let native_base64_exports = List.concat [
  List.map (fun (name,th) -> ("Source_projection." ^ name,th)) Source_projection.source_projection_theorems;
  List.map (fun (name,th) -> ("Source_prop_execution." ^ name,th)) Source_prop_execution.source_prop_execution_theorems;
  List.map (fun (name,th) -> ("Source_judgments." ^ name,th)) Source_judgments.source_judgment_theorems;
  ["Source_universes.SOURCE_UNIVERSES",Source_universes.SOURCE_UNIVERSES; "Source_universes.SOURCE_CONCRETE_KERNEL_SOUND",Source_universes.SOURCE_CONCRETE_KERNEL_SOUND];
  List.map (fun (name,th) -> ("Recursor_transfer." ^ name,th)) Recursor_transfer.recursor_transfer_theorems;
  List.map (fun (name,th) -> ("Plain_rule." ^ name,th)) Plain_rule.plain_rule_theorems;
  List.map (fun (name,th) -> ("Nat_iota." ^ name,th)) Nat_iota.nat_iota_theorems;
  List.map (fun (name,th) -> ("Nat_plain_rules." ^ name,th)) Nat_plain_rules.nat_plain_rule_theorems;
  List.map (fun (name,th) -> ("Source_iota." ^ name,th)) Source_iota.source_iota_theorems;
  List.map (fun (name,th) -> ("Source_iota_certificates." ^ name,th)) Source_iota_certificates.source_iota_certificates_theorems;
  List.map (fun (name,th) -> ("Source_iota_nat." ^ name,th)) Source_iota_nat.source_iota_nat_theorems;
  List.map (fun (name,th) -> ("Source_nat_reduction." ^ name,th)) Source_nat_reduction.source_nat_reduction_theorems;
  List.map (fun (name,th) -> ("Source_major." ^ name,th)) Source_major.source_major_theorems;
  List.map (fun (name,th) -> ("Source_nat_execution." ^ name,th)) Source_nat_execution.source_nat_execution_theorems;
  List.map (fun (name,th) -> ("Source_iota_facts." ^ name,th)) Source_iota_facts.source_iota_facts_theorems;
  List.map (fun (name,th) -> ("Source_major_sound." ^ name,th)) Source_major_sound.source_major_sound_theorems;
  List.map (fun (name,th) -> ("Source_quot_execution." ^ name,th)) Source_quot_execution.source_quot_execution_theorems;
  List.map (fun (name,th) -> ("Source_telescope." ^ name,th)) Source_telescope.source_telescope_theorems;
  List.map (fun (name,th) -> ("Source_iota_fit." ^ name,th)) Source_iota_fit.source_iota_fit_theorems;
  List.map (fun (name,th) -> ("Source_quot_reduction." ^ name,th)) Source_quot_reduction.source_quot_reduction_theorems;
  List.map (fun (name,th) -> ("Quot_rule_values." ^ name,th)) Quot_rule_values.quot_rule_values_theorems;
  List.map (fun (name,th) -> ("Quot_spine_values." ^ name,th)) Quot_spine_values.quot_spine_values_theorems;
  List.map (fun (name,th) -> ("Quot_rule_graded." ^ name,th)) Quot_rule_graded.quot_rule_graded_theorems;
  List.map (fun (name,th) -> ("Quot_lift_reduction." ^ name,th)) Quot_lift_reduction.quot_lift_reduction_theorems;
  List.map (fun (name,th) -> ("Source_quot_certificates." ^ name,th)) Source_quot_certificates.source_quot_certificates_theorems;
  List.map (fun (name,th) -> ("Source_quot_fire." ^ name,th)) Source_quot_fire.source_quot_fire_theorems;
  List.map (fun (name,th) -> ("Source_quot_lift." ^ name,th)) Source_quot_lift.source_quot_lift_theorems;
  List.map (fun (name,th) -> ("Source_whnf_core." ^ name,th)) Source_whnf_core.source_whnf_core_theorems;
  List.map (fun (name,th) -> ("Source_whnf_core_sound." ^ name,th)) Source_whnf_core_sound.source_whnf_core_sound_theorems;
  List.map (fun (name,th) -> ("Source_nat_arithmetic." ^ name,th)) Source_nat_arithmetic.source_nat_arithmetic_theorems;
  List.map (fun (name,th) -> ("Source_native." ^ name,th)) Source_native.source_native_theorems;
  List.map (fun (name,th) -> ("Source_whnf_loop." ^ name,th)) Source_whnf_loop.source_whnf_loop_theorems;
  List.map (fun (name,th) -> ("Source_whnf_loop_sound." ^ name,th)) Source_whnf_loop_sound.source_whnf_loop_sound_theorems;
  List.map (fun (name,th) -> ("Source_prop_read." ^ name,th)) Source_prop_read.source_prop_read_theorems;
  List.map (fun (name,th) -> ("Source_certificates." ^ name,th)) Source_certificates.source_certificates_theorems;
  List.map (fun (name,th) -> ("Source_defeq_body." ^ name,th)) Source_defeq_body.source_defeq_body_theorems;
  List.map (fun (name,th) -> ("Source_knot." ^ name,th)) Source_knot.source_knot_theorems;
  List.map (fun (name,th) -> ("Source_knot_shapes." ^ name,th)) Source_knot_shapes.source_knot_shapes_theorems;
  List.map (fun (name,th) -> ("Source_knot_prop." ^ name,th)) Source_knot_prop.source_knot_prop_theorems;
  List.map (fun (name,th) -> ("Source_infer_full_sound." ^ name,th)) Source_infer_full_sound.source_infer_full_sound_theorems;
  List.map (fun (name,th) -> ("Source_infer_io_sound." ^ name,th)) Source_infer_io_sound.source_infer_io_sound_theorems;
  List.map (fun (name,th) -> ("Source_certificate_sound." ^ name,th)) Source_certificate_sound.source_certificate_sound_theorems;
  List.map (fun (name,th) -> ("Source_delta_sound." ^ name,th)) Source_delta_sound.source_delta_sound_theorems;
  List.map (fun (name,th) -> ("Source_lazy_step_sound." ^ name,th)) Source_lazy_step_sound.source_lazy_step_sound_theorems;
  List.map (fun (name,th) -> ("Source_lazy_loop_sound." ^ name,th)) Source_lazy_loop_sound.source_lazy_loop_sound_theorems;
  List.map (fun (name,th) -> ("Source_lazy_projection_sound." ^ name,th)) Source_lazy_projection_sound.source_lazy_projection_sound_theorems;
  List.map (fun (name,th) -> ("Source_compare_sound." ^ name,th)) Source_compare_sound.source_compare_sound_theorems;
  List.map (fun (name,th) -> ("Source_equality_sound." ^ name,th)) Source_equality_sound.source_equality_sound_theorems;
  List.map (fun (name,th) -> ("Source_stuck_cases." ^ name,th)) Source_stuck_cases.source_stuck_cases_theorems;
  List.map (fun (name,th) -> ("Source_stuck_sound." ^ name,th)) Source_stuck_sound.source_stuck_sound_theorems;
  List.map (fun (name,th) -> ("Source_offset_sound." ^ name,th)) Source_offset_sound.source_offset_sound_theorems;
  List.map (fun (name,th) -> ("Source_argument." ^ name,th)) Source_argument.source_argument_theorems;
  List.map (fun (name,th) -> ("Source_equality_execution." ^ name,th)) Source_equality_execution.source_equality_execution_theorems;
  List.map (fun (name,th) -> ("Source_native_values." ^ name,th)) Source_native_values.source_native_values_theorems;
  List.map (fun (name,th) -> ("Source_native_sound." ^ name,th)) Source_native_sound.source_native_sound_theorems;
  List.map (fun (name,th) -> ("Source_native_execution." ^ name,th)) Source_native_execution.source_native_execution_theorems;
  List.map (fun (name,th) -> ("Source_prop_inst." ^ name,th)) Source_prop_inst.source_prop_inst_theorems;
  List.map (fun (name,th) -> ("Source_prop_wrappers." ^ name,th)) Source_prop_wrappers.source_prop_wrappers_theorems;
  List.map (fun (name,th) -> ("Source_identity_syntax." ^ name,th)) Source_identity_syntax.source_identity_syntax_theorems;
  List.map (fun (name,th) -> ("Source_identity_reduction." ^ name,th)) Source_identity_reduction.source_identity_reduction_theorems;
  List.map (fun (name,th) -> ("Source_identity_unwrap." ^ name,th)) Source_identity_unwrap.source_identity_unwrap_theorems;
  List.map (fun (name,th) -> ("Source_prop_levels." ^ name,th)) Source_prop_levels.source_prop_levels_theorems;
  List.map (fun (name,th) -> ("Source_type_former." ^ name,th)) Source_type_former.source_type_former_theorems;
  List.map (fun (name,th) -> ("Source_type_application." ^ name,th)) Source_type_application.source_type_application_theorems;
 ]
let () =
  let exports = native_base64_exports in
  if List.length exports <> 419 then failwith "NATIVE BASE64: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 419
  then failwith "NATIVE BASE64: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] then failwith ("NATIVE BASE64: open hypotheses " ^ name);
    Printf.printf "[NATIVE BASE64 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE BASE64 EXPORT AUDIT PASS] closed_exports=419 exactly_three_source_axioms=true\n%!"
