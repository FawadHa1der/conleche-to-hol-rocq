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

let native_static32_exports = List.concat [
  List.map (fun (name,th) -> ("Source_nat_pins." ^ name,th)) Source_nat_pins.source_nat_pins_theorems;
  List.map (fun (name,th) -> ("Source_nat_growth." ^ name,th)) Source_nat_growth.source_nat_growth_theorems;
  ["Source_basis_syntax.SOURCE_BASIS_DECLARATIONS",Source_basis_syntax.SOURCE_BASIS_DECLARATIONS; "Source_basis_syntax.SOURCE_BASIS_NAMES",Source_basis_syntax.SOURCE_BASIS_NAMES];
  List.map (fun (name,th) -> ("Source_basis_stage." ^ name,th)) Source_basis_stage.source_basis_stage_theorems;
  List.map (fun (name,th) -> ("Source_value_install." ^ name,th)) Source_value_install.source_value_install_theorems;
  List.map (fun (name,th) -> ("Source_basis_grading." ^ name,th)) Source_basis_grading.source_basis_grading_theorems;
  List.map (fun (name,th) -> ("Source_block_parameter_fit." ^ name,th)) Source_block_parameter_fit.source_block_parameter_fit_theorems;
  List.map (fun (name,th) -> ("Source_field_sort_semantics." ^ name,th)) Source_field_sort_semantics.source_field_sort_semantics_theorems;
  List.map (fun (name,th) -> ("Source_binding_context." ^ name,th)) Source_binding_context.source_binding_context_theorems;
  List.map (fun (name,th) -> ("Source_variable_context." ^ name,th)) Source_variable_context.source_variable_context_theorems;
  List.map (fun (name,th) -> ("Source_known_variables." ^ name,th)) Source_known_variables.source_known_variables_theorems;
  List.map (fun (name,th) -> ("Source_bound_variables." ^ name,th)) Source_bound_variables.source_bound_variables_theorems;
  List.map (fun (name,th) -> ("Source_hole_annotations." ^ name,th)) Source_hole_annotations.source_hole_annotations_theorems;
  List.map (fun (name,th) -> ("Source_crest_apps." ^ name,th)) Source_crest_apps.source_crest_apps_theorems;
  List.map (fun (name,th) -> ("Source_crest_parameters." ^ name,th)) Source_crest_parameters.source_crest_parameters_theorems;
  List.map (fun (name,th) -> ("Source_crest_opened." ^ name,th)) Source_crest_opened.source_crest_opened_theorems;
  List.map (fun (name,th) -> ("Source_replacement_known." ^ name,th)) Source_replacement_known.source_replacement_known_theorems;
  List.map (fun (name,th) -> ("Source_crest_bindings." ^ name,th)) Source_crest_bindings.source_crest_bindings_theorems;
  List.map (fun (name,th) -> ("Source_hole_binding_scope." ^ name,th)) Source_hole_binding_scope.source_hole_binding_scope_theorems;
  List.map (fun (name,th) -> ("Source_hole_binding_append." ^ name,th)) Source_hole_binding_append.source_hole_binding_append_theorems;
  List.map (fun (name,th) -> ("Source_hole_bindings." ^ name,th)) Source_hole_bindings.source_hole_bindings_theorems;
  List.map (fun (name,th) -> ("Source_open_bindings." ^ name,th)) Source_open_bindings.source_open_bindings_theorems;
  List.map (fun (name,th) -> ("Source_block_bindings." ^ name,th)) Source_block_bindings.source_block_bindings_theorems;
  List.map (fun (name,th) -> ("Source_block_crest." ^ name,th)) Source_block_crest.source_block_crest_theorems;
  List.map (fun (name,th) -> ("Source_target_params." ^ name,th)) Source_target_params.source_target_params_theorems;
  List.map (fun (name,th) -> ("Source_canonical_erasure." ^ name,th)) Source_canonical_erasure.source_canonical_erasure_theorems;
  List.map (fun (name,th) -> ("Source_canonical_parameters." ^ name,th)) Source_canonical_parameters.source_canonical_parameters_theorems;
  List.map (fun (name,th) -> ("Source_canonical_context." ^ name,th)) Source_canonical_context.source_canonical_context_theorems;
  List.map (fun (name,th) -> ("Source_ctor_return." ^ name,th)) Source_ctor_return.source_ctor_return_theorems;
  List.map (fun (name,th) -> ("Source_member_holes." ^ name,th)) Source_member_holes.source_member_holes_theorems;
  List.map (fun (name,th) -> ("Source_hole_satisfaction." ^ name,th)) Source_hole_satisfaction.source_hole_satisfaction_theorems;
  List.map (fun (name,th) -> ("Source_normal_fields." ^ name,th)) Source_normal_fields.source_normal_fields_theorems;
 ]
let () =
  let exports = native_static32_exports in
  if List.length exports <> 137 then failwith "NATIVE STATIC32: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 137
  then failwith "NATIVE STATIC32: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE STATIC32: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE STATIC32 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE STATIC32 EXPORT AUDIT PASS] closed_exports=137 exactly_three_source_axioms=true\n%!"
