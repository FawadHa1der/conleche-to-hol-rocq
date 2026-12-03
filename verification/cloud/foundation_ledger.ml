open Hol_fast
let same_terms xs ys = List.length xs = List.length ys &&
  List.for_all2 (fun x y -> aconv (concl x) (concl y) && hyp x = hyp y) xs ys
let rec drop n xs = if n = 0 then xs else match xs with
  | [] -> failwith "CLOUD FOUNDATION missing historical definitions"
  | _::rest -> drop (n - 1) rest
let emit kind i th =
  Printf.printf "CLOUD_FOUNDATION_TERM\t%s\t%d\t%d\t%d\t%s\n%!" kind i
    (List.length (hyp th)) (List.length (frees (concl th)))
    (Native_foundation_export_audit.native_export_hex (Native_foundation_export_audit.native_export_term (concl th)))
let () =
  let ax = axioms () and defs = definitions () and rw = basic_rewrites () in
  if not (same_terms ax Foundation_prestate.before_axioms) ||
     not (same_terms rw Foundation_prestate.before_rewrites) ||
     List.length defs < List.length Foundation_prestate.before_definitions ||
     not (same_terms (drop (List.length defs - List.length Foundation_prestate.before_definitions) defs)
       Foundation_prestate.before_definitions)
  then failwith "CLOUD FOUNDATION changed prior axiom/definition/rewrite registry";
  if not (List.for_all (fun th -> hyp th = []) (ax @ defs @ rw))
  then failwith "CLOUD FOUNDATION open state theorem";
  if not (List.for_all (fun row -> List.mem row (types ())) Foundation_prestate.before_types) ||
     not (List.for_all (fun row -> List.mem row (constants ())) Foundation_prestate.before_constants)
  then failwith "CLOUD FOUNDATION changed prior types/constants";
  let exports = List.map (fun (n,t) -> "foundation." ^ n,t) Core_audit.foundation_theorems @
    List.map (fun (n,t) -> "checker." ^ n,t) Checker_foundation.checker_foundation_theorems in
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("CLOUD FOUNDATION open export " ^ name);
    Printf.printf "CLOUD_FOUNDATION_CLOSED\t%s\t0\t0\n%!" name) exports;
  List.iteri (emit "AXIOM") ax;
  List.iteri (emit "DEFINITION") defs;
  List.iteri (emit "REWRITE") rw;
  List.iteri (fun i (n,a) -> Printf.printf "CLOUD_FOUNDATION_TYPE\t%d\t%s\t%d\n%!" i
    (Native_foundation_export_audit.native_export_hex n) a) (types ());
  List.iteri (fun i (n,t) -> Printf.printf "CLOUD_FOUNDATION_CONSTANT\t%d\t%s\t%s\n%!" i
    (Native_foundation_export_audit.native_export_hex n)
    (Native_foundation_export_audit.native_export_hex (Native_foundation_export_audit.native_export_type t))) (constants ());
  Printf.printf "CLOUD_FOUNDATION_PASS exports=416 axioms=%d definitions=%d rewrites=%d new_definitions=%d\n%!"
    (List.length ax) (List.length defs) (List.length rw)
    (List.length defs - List.length Foundation_prestate.before_definitions)
