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

let native_static_third32_exports = List.concat [
  List.map (fun (name,th) -> ("Source_class_records." ^ name,th)) Source_class_records.source_class_records_theorems;
  List.map (fun (name,th) -> ("Source_block_pass_records." ^ name,th)) Source_block_pass_records.source_block_pass_records_theorems;
  List.map (fun (name,th) -> ("Source_nest_root." ^ name,th)) Source_nest_root.source_nest_root_theorems;
  List.map (fun (name,th) -> ("Source_target_major." ^ name,th)) Source_target_major.source_target_major_theorems;
  List.map (fun (name,th) -> ("Source_class_targets." ^ name,th)) Source_class_targets.source_class_targets_theorems;
  List.map (fun (name,th) -> ("Source_block_pass." ^ name,th)) Source_block_pass.source_block_pass_theorems;
  List.map (fun (name,th) -> ("Source_projection_syntax." ^ name,th)) Source_projection_syntax.source_projection_syntax_theorems;
  List.map (fun (name,th) -> ("Source_projection_install." ^ name,th)) Source_projection_install.source_projection_install_theorems;
  List.map (fun (name,th) -> ("Source_table_invariant." ^ name,th)) Source_table_invariant.source_table_invariant_theorems;
  List.map (fun (name,th) -> ("Source_block_table_invariant." ^ name,th)) Source_block_table_invariant.source_block_table_invariant_theorems;
  List.map (fun (name,th) -> ("Source_class_generate." ^ name,th)) Source_class_generate.source_class_generate_theorems;
  List.map (fun (name,th) -> ("Source_class_fields." ^ name,th)) Source_class_fields.source_class_fields_theorems;
  List.map (fun (name,th) -> ("Source_block_parts." ^ name,th)) Source_block_parts.source_block_parts_theorems;
  List.map (fun (name,th) -> ("Source_rec_names." ^ name,th)) Source_rec_names.source_rec_names_theorems;
  List.map (fun (name,th) -> ("Source_rec_rulecheck." ^ name,th)) Source_rec_rulecheck.source_rec_rulecheck_theorems;
  List.map (fun (name,th) -> ("Source_rec_typecheck." ^ name,th)) Source_rec_typecheck.source_rec_typecheck_theorems;
  List.map (fun (name,th) -> ("Source_rec_stage." ^ name,th)) Source_rec_stage.source_rec_stage_theorems;
  List.map (fun (name,th) -> ("Source_rec_store." ^ name,th)) Source_rec_store.source_rec_store_theorems;
  List.map (fun (name,th) -> ("Source_block_tail." ^ name,th)) Source_block_tail.source_block_tail_theorems;
  List.map (fun (name,th) -> ("Source_value_scope." ^ name,th)) Source_value_scope.source_value_scope_theorems;
  List.map (fun (name,th) -> ("Source_rule_scope." ^ name,th)) Source_rule_scope.source_rule_scope_theorems;
  List.map (fun (name,th) -> ("Source_nested_pins." ^ name,th)) Source_nested_pins.source_nested_pins_theorems;
  List.map (fun (name,th) -> ("Source_rule_rhs_install." ^ name,th)) Source_rule_rhs_install.source_rule_rhs_install_theorems;
  List.map (fun (name,th) -> ("Source_rec_indices." ^ name,th)) Source_rec_indices.source_rec_indices_theorems;
  List.map (fun (name,th) -> ("Source_table_scope." ^ name,th)) Source_table_scope.source_table_scope_theorems;
  List.map (fun (name,th) -> ("Source_stored_rec_scope." ^ name,th)) Source_stored_rec_scope.source_stored_rec_scope_theorems;
  List.map (fun (name,th) -> ("Source_rule_scope_install." ^ name,th)) Source_rule_scope_install.source_rule_scope_install_theorems;
  List.map (fun (name,th) -> ("Source_block_iota_scopes." ^ name,th)) Source_block_iota_scopes.source_block_iota_scopes_theorems;
  List.map (fun (name,th) -> ("Source_former_items." ^ name,th)) Source_former_items.source_former_items_theorems;
  List.map (fun (name,th) -> ("Source_block_decl_scope." ^ name,th)) Source_block_decl_scope.source_block_decl_scope_theorems;
  List.map (fun (name,th) -> ("Source_axiom_pins." ^ name,th)) Source_axiom_pins.source_axiom_pins_theorems;
  List.map (fun (name,th) -> ("Source_basis_scope." ^ name,th)) Source_basis_scope.source_basis_scope_theorems;
 ]
let () =
  let exports = native_static_third32_exports in
  if List.length exports <> 166 then failwith "NATIVE STATIC THIRD32: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 166
  then failwith "NATIVE STATIC THIRD32: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE STATIC THIRD32: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE STATIC THIRD32 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE STATIC THIRD32 EXPORT AUDIT PASS] closed_exports=166 exactly_three_source_axioms=true\n%!"
