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

let native_checked_parts4_exports = List.concat [
  List.map (fun (name,th) -> ("Source_large_prop_runs." ^ name,th)) Source_large_prop_runs.source_large_prop_runs_theorems;
  List.map (fun (name,th) -> ("Source_field_recovery_checks." ^ name,th)) Source_field_recovery_checks.source_field_recovery_checks_theorems;
  List.map (fun (name,th) -> ("Source_sum_ctor_field_checks." ^ name,th)) Source_sum_ctor_field_checks.source_sum_ctor_field_checks_theorems;
  List.map (fun (name,th) -> ("Source_projection_checked_parts." ^ name,th)) Source_projection_checked_parts.source_projection_checked_parts_theorems;
 ]
let () =
  let exports = native_checked_parts4_exports in
  if List.length exports <> 9 then failwith "NATIVE CHECKED PARTS4: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 9
  then failwith "NATIVE CHECKED PARTS4: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE CHECKED PARTS4: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE CHECKED PARTS4 EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE CHECKED PARTS4 EXPORT AUDIT PASS] closed_exports=9 exactly_three_source_axioms=true\n%!"
