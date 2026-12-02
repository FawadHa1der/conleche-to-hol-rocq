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

let native_static_fourth32_exports = List.concat [
  List.map (fun (name,th) -> ("Source_eq_signatures." ^ name,th)) Source_eq_signatures.source_eq_signatures_theorems;
  List.map (fun (name,th) -> ("Source_eq_recursor." ^ name,th)) Source_eq_recursor.source_eq_recursor_theorems;
  List.map (fun (name,th) -> ("Source_eq_grading." ^ name,th)) Source_eq_grading.source_eq_grading_theorems;
  List.map (fun (name,th) -> ("Source_nat_grading." ^ name,th)) Source_nat_grading.source_nat_grading_theorems;
  List.map (fun (name,th) -> ("Source_quot_signatures." ^ name,th)) Source_quot_signatures.source_quot_signatures_theorems;
  List.map (fun (name,th) -> ("Source_quot_ind_signature." ^ name,th)) Source_quot_ind_signature.source_quot_ind_signature_theorems;
  List.map (fun (name,th) -> ("Source_quot_lift_signature." ^ name,th)) Source_quot_lift_signature.source_quot_lift_signature_theorems;
  List.map (fun (name,th) -> ("Source_quot_sound_signature." ^ name,th)) Source_quot_sound_signature.source_quot_sound_signature_theorems;
  List.map (fun (name,th) -> ("Source_quot_grading." ^ name,th)) Source_quot_grading.source_quot_grading_theorems;
  List.map (fun (name,th) -> ("Source_zero_grading." ^ name,th)) Source_zero_grading.source_zero_grading_theorems;
  List.map (fun (name,th) -> ("Source_basis_model." ^ name,th)) Source_basis_model.source_basis_model_theorems;
  List.map (fun (name,th) -> ("Source_canon_info." ^ name,th)) Source_canon_info.source_canon_info_theorems;
  List.map (fun (name,th) -> ("Source_pins." ^ name,th)) Source_pins.source_pins_theorems;
  List.map (fun (name,th) -> ("Source_quotient_stage." ^ name,th)) Source_quotient_stage.source_quotient_stage_theorems;
  List.map (fun (name,th) -> ("Source_trust_pins." ^ name,th)) Source_trust_pins.source_trust_pins_theorems;
  List.map (fun (name,th) -> ("Source_trust_stage." ^ name,th)) Source_trust_stage.source_trust_stage_theorems;
  List.map (fun (name,th) -> ("Source_axiom_stage." ^ name,th)) Source_axiom_stage.source_axiom_stage_theorems;
  List.map (fun (name,th) -> ("Source_basis_iota_scope." ^ name,th)) Source_basis_iota_scope.source_basis_iota_scope_theorems;
  List.map (fun (name,th) -> ("Source_block_iota_install." ^ name,th)) Source_block_iota_install.source_block_iota_install_theorems;
  List.map (fun (name,th) -> ("Source_inductive_stage." ^ name,th)) Source_inductive_stage.source_inductive_stage_theorems;
  List.map (fun (name,th) -> ("Source_nat_context." ^ name,th)) Source_nat_context.source_nat_context_theorems;
  List.map (fun (name,th) -> ("Source_nat_equations." ^ name,th)) Source_nat_equations.source_nat_equations_theorems;
  List.map (fun (name,th) -> ("Source_nat_signatures." ^ name,th)) Source_nat_signatures.source_nat_signatures_theorems;
  List.map (fun (name,th) -> ("Source_nat_term_typing." ^ name,th)) Source_nat_term_typing.source_nat_term_typing_theorems;
  List.map (fun (name,th) -> ("Source_nat_equation_typing." ^ name,th)) Source_nat_equation_typing.source_nat_equation_typing_theorems;
  List.map (fun (name,th) -> ("Source_nat_fragment." ^ name,th)) Source_nat_fragment.source_nat_fragment_theorems;
  List.map (fun (name,th) -> ("Source_nat_structural." ^ name,th)) Source_nat_structural.source_nat_structural_theorems;
  List.map (fun (name,th) -> ("Source_nat_install_facts." ^ name,th)) Source_nat_install_facts.source_nat_install_facts_theorems;
  List.map (fun (name,th) -> ("Source_nat_substitution." ^ name,th)) Source_nat_substitution.source_nat_substitution_theorems;
  List.map (fun (name,th) -> ("Source_axiom_install." ^ name,th)) Source_axiom_install.source_axiom_install_theorems;
  List.map (fun (name,th) -> ("Source_logic_values." ^ name,th)) Source_logic_values.source_logic_values_theorems;
  List.map (fun (name,th) -> ("Source_propext_values." ^ name,th)) Source_propext_values.source_propext_values_theorems;
 ]
let () =
  let exports = native_static_fourth32_exports in
  if List.length exports <> 171 then failwith "NATIVE STATIC FOURTH32: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 171
  then failwith "NATIVE STATIC FOURTH32: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE STATIC FOURTH32: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE STATIC FOURTH32 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE STATIC FOURTH32 EXPORT AUDIT PASS] closed_exports=171 exactly_three_source_axioms=true\n%!"
