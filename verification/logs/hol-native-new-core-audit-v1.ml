(* New native-core audit only; uses original Linux interfaces.
   No new axiom, definition, theorem oracle, or unsafe cast is introduced.
   This checks the source-defined axioms and already derived core rewrites. *)
open Hol_fast

let native_core_expected_axioms = List.map parse_term [
  "!t:A->B. (\\x. t x) = t";
  "!P (x:A). P x ==> P((@) P)";
  "?f:ind->ind. ONE_ONE f /\\ ~(ONTO f)"
]

let native_core_closed th = hyp th = []

let native_core_is_reflexivity_rewrite th =
  try
    let _, body = strip_forall (concl th) in
    let left, right = dest_eq body in
    let x, y = dest_eq left in
    aconv x y && aconv right (parse_term "T") && native_core_closed th
  with Failure _ -> false

let () =
  let actual = axioms () in
  if List.length actual <> 3 ||
     not (List.for_all native_core_closed actual) ||
     not (List.for_all
       (fun expected -> List.exists (fun th -> aconv expected (concl th)) actual)
       native_core_expected_axioms)
  then failwith "NATIVE CORE AUDIT: unexpected HOL axiom set";
  let defs = definitions () in
  let rewrites = basic_rewrites () in
  if defs = [] || rewrites = [] ||
     not (List.for_all native_core_closed defs) ||
     not (List.for_all native_core_closed rewrites) ||
     not (List.exists native_core_is_reflexivity_rewrite rewrites)
  then failwith "NATIVE CORE AUDIT: missing closed core proof evidence";
  Printf.printf
    "[NATIVE HOL CORE AUDIT PASS] exactly_three_source_axioms=true closed_definitions=%d closed_rewrites=%d closed_reflexivity_rewrite=true\n%!"
    (List.length defs) (List.length rewrites)
