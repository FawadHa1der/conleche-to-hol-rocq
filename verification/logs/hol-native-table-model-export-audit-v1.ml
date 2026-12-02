(* Exact freshly compiled source array; no proof construction or new axiom. *)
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

let native_table_model_exports = List.concat [
  List.map (fun (name,th) -> ("Source_projection_table_model." ^ name,th)) Source_projection_table_model.source_projection_table_model_theorems;
 ]
let () =
  let exports = native_table_model_exports in
  if List.length exports <> 3 then failwith "NATIVE TABLE MODEL: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 3
  then failwith "NATIVE TABLE MODEL: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE TABLE MODEL: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE TABLE MODEL EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE TABLE MODEL EXPORT AUDIT PASS] closed_exports=3 exactly_three_source_axioms=true\n%!"
