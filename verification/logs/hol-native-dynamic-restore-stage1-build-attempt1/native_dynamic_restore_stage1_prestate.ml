(* Load only after a fresh authenticated child admission. No proof construction. *)
open Hol_fast

let check_closed_state () =
  let actual = axioms () in
  let expected = Native_core_audit.native_core_expected_axioms in
  if List.length actual <> 3 || List.length expected <> 3 ||
     not (List.for_all (fun th -> hyp th = []) actual) ||
     not (List.for_all (fun tm -> List.exists (fun th -> aconv tm (concl th)) actual) expected) ||
     not (List.for_all (fun th -> List.exists (fun tm -> aconv tm (concl th)) expected) actual)
  then failwith "DYNAMIC RESTORE STAGE1: unexpected source axiom set";
  if not (List.for_all (fun th -> hyp th = []) (definitions ())) ||
     not (List.for_all (fun th -> hyp th = []) (basic_rewrites ()))
  then failwith "DYNAMIC RESTORE STAGE1: open definition or basic rewrite"

let before_axioms = List.map concl (axioms ())
let before_definitions = definitions ()
let before_rewrites = basic_rewrites ()
let () =
  check_closed_state ();
  Printf.printf "[DYNAMIC RESTORE STAGE1 PRESTATE PASS] source_axioms=3 definitions=%d rewrites=%d\n%!"
    (List.length before_definitions) (List.length before_rewrites)
