(* Source-only stage2 auditor. No theorem or axiom construction. *)
open Hol_fast
let check_closed_state () =
  let actual = axioms () in
  let expected = Native_core_audit.native_core_expected_axioms in
  if List.length actual <> 3 || List.length expected <> 3 ||
     not (List.for_all (fun th -> hyp th = []) actual) ||
     not (List.for_all (fun tm -> List.exists (fun th -> aconv tm (concl th)) actual) expected) ||
     not (List.for_all (fun th -> List.exists (fun tm -> aconv tm (concl th)) expected) actual)
  then failwith "DYNAMIC RESTORE STAGE2: unexpected source axiom set";
  if not (List.for_all (fun th -> hyp th = []) (definitions ())) ||
     not (List.for_all (fun th -> hyp th = []) (basic_rewrites ()))
  then failwith "DYNAMIC RESTORE STAGE2: open definition or rewrite"
let encode tm = Native_foundation_export_audit.native_export_hex
  (Native_foundation_export_audit.native_export_term tm)
let before_axioms = List.map concl (axioms ())
let before_definitions = definitions ()
let before_rewrites = basic_rewrites ()
let before_types = types ()
let before_constants = constants ()
let () =
  check_closed_state ();
  List.iteri (fun i tm ->
    Printf.printf "[DYNAMIC RESTORE STAGE2 BEFORE AXIOM] %d %s\n%!" i (encode tm)) before_axioms;
  Printf.printf "[DYNAMIC RESTORE STAGE2 PRESTATE PASS] source_axioms=3 definitions=%d rewrites=%d types=%d constants=%d\n%!"
    (List.length before_definitions) (List.length before_rewrites)
    (List.length before_types) (List.length before_constants)
