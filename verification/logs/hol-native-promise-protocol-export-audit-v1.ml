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

let native_promise_protocol_exports = List.concat [
  List.map (fun (name,th) -> ("Source_actual_promise_protocol." ^ name,th)) Source_actual_promise_protocol.source_actual_promise_protocol_theorems;
 ]
let () =
  let exports = native_promise_protocol_exports in
  if List.length exports <> 21 then failwith "NATIVE PROMISE PROTOCOL: wrong export count";
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 21
  then failwith "NATIVE PROMISE PROTOCOL: duplicate export name";
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("NATIVE PROMISE PROTOCOL: nonclosed theorem " ^ name);
    Printf.printf "[NATIVE PROMISE PROTOCOL EXPORT] %s %s\n%!" name
      (Native_foundation_export_audit.native_export_hex
        (Native_foundation_export_audit.native_export_term (concl th)))) exports;
  native_session_check_closed_state ();
  Printf.printf "[NATIVE PROMISE PROTOCOL EXPORT AUDIT PASS] closed_exports=21 exactly_three_source_axioms=true\n%!"
