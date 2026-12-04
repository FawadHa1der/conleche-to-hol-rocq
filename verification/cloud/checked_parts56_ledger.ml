open Hol_fast
let same_terms xs ys = List.length xs = List.length ys &&
  List.for_all2 (fun x y -> aconv (concl x) (concl y) && hyp x = hyp y) xs ys
let rec drop n xs = if n = 0 then xs else match xs with
  | [] -> failwith "CLOUD CHECKED_PARTS56 missing historical definitions"
  | _::rest -> drop (n - 1) rest
let emit kind i th =
  Printf.printf "CLOUD_CHECKED_PARTS56_TERM\t%s\t%d\t%d\t%d\t%s\n%!" kind i
    (List.length (hyp th)) (List.length (frees (concl th)))
    (Native_foundation_export_audit.native_export_hex (Native_foundation_export_audit.native_export_term (concl th)))
let () =
  let ax = axioms () and defs = definitions () and rw = basic_rewrites () in
  if not (same_terms ax Checked_parts56_prestate.before_axioms) ||
     not (same_terms rw Checked_parts56_prestate.before_rewrites) ||
     List.length defs < List.length Checked_parts56_prestate.before_definitions ||
     not (same_terms (drop (List.length defs - List.length Checked_parts56_prestate.before_definitions) defs)
       Checked_parts56_prestate.before_definitions)
  then failwith "CLOUD CHECKED_PARTS56 changed prior axiom/definition/rewrite registry";
  if not (List.for_all (fun th -> hyp th = []) (ax @ defs @ rw))
  then failwith "CLOUD CHECKED_PARTS56 open state theorem";
  if not (List.for_all (fun row -> List.mem row (types ())) Checked_parts56_prestate.before_types) ||
     not (List.for_all (fun row -> List.mem row (constants ())) Checked_parts56_prestate.before_constants)
  then failwith "CLOUD CHECKED_PARTS56 changed prior types/constants";
  let exports = Native_checked_parts56_export_audit.native_checked_parts56_exports in
  List.iter (fun (name,th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("CLOUD CHECKED_PARTS56 open export " ^ name);
    Printf.printf "CLOUD_CHECKED_PARTS56_CLOSED\t%s\t0\t0\n%!" name) exports;
  List.iteri (emit "AXIOM") ax;
  List.iteri (emit "DEFINITION") defs;
  List.iteri (emit "REWRITE") rw;
  List.iteri (fun i (n,a) -> Printf.printf "CLOUD_CHECKED_PARTS56_TYPE\t%d\t%s\t%d\n%!" i
    (Native_foundation_export_audit.native_export_hex n) a) (types ());
  List.iteri (fun i (n,t) -> Printf.printf "CLOUD_CHECKED_PARTS56_CONSTANT\t%d\t%s\t%s\n%!" i
    (Native_foundation_export_audit.native_export_hex n)
    (Native_foundation_export_audit.native_export_hex (Native_foundation_export_audit.native_export_type t))) (constants ());
  Printf.printf "CLOUD_CHECKED_PARTS56_PASS exports=250 axioms=%d definitions=%d rewrites=%d new_definitions=%d\n%!"
    (List.length ax) (List.length defs) (List.length rw)
    (List.length defs - List.length Checked_parts56_prestate.before_definitions)
