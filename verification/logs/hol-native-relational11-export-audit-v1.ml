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

let native_relational11_exports = List.concat [
  List.map (fun (name,th) -> ("Set_model_nested_clause." ^ name,th)) Set_model_nested_clause.set_model_nested_clause_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_data." ^ name,th)) Set_model_nested_data.set_model_nested_data_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_kit." ^ name,th)) Set_model_nested_kit.set_model_nested_kit_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_rel_kit." ^ name,th)) Set_model_nested_rel_kit.set_model_nested_rel_kit_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_rel_calls." ^ name,th)) Set_model_nested_rel_calls.set_model_nested_rel_calls_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_rel_step." ^ name,th)) Set_model_nested_rel_step.set_model_nested_rel_step_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_calls." ^ name,th)) Set_model_nested_calls.set_model_nested_calls_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_step." ^ name,th)) Set_model_nested_step.set_model_nested_step_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_depth." ^ name,th)) Set_model_nested_depth.set_model_nested_depth_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_rel_depth." ^ name,th)) Set_model_nested_rel_depth.set_model_nested_rel_depth_theorems;
  List.map (fun (name,th) -> ("Set_model_nested_rel_induction." ^ name,th)) Set_model_nested_rel_induction.set_model_nested_rel_induction_theorems;
 ]
let () =
  let exports = native_relational11_exports in
  if List.length exports <> 22 then failwith "NATIVE RELATIONAL11: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 22
  then failwith "NATIVE RELATIONAL11: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] then failwith ("NATIVE RELATIONAL11: open hypotheses " ^ name);
    Printf.printf "[NATIVE RELATIONAL11 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE RELATIONAL11 EXPORT AUDIT PASS] closed_exports=22 exactly_three_source_axioms=true\n%!"
