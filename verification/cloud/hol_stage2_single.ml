(* Replay the accepted Linux prefix and the ordered stage 2 initializers in
   one supervised OCaml process. No server, child processes, or load queue. *)
open Hol_fast

let check_state () =
  let expected = Native_core_audit.native_core_expected_axioms in
  let actual = axioms () in
  if List.length actual <> 3 || List.length expected <> 3 ||
     not (List.for_all (fun tm ->
       List.exists (fun th -> aconv tm (concl th)) actual) expected)
  then failwith "unexpected HOL axioms";
  if not (List.for_all (fun th -> hyp th = [])
            (actual @ definitions () @ basic_rewrites ()))
  then failwith "open HOL axiom, definition or rewrite"

(* Preserve the complete phase format of hol_stage2_linux_runtime_contract_v1. *)
let hex = Native_foundation_export_audit.native_export_hex
let emit_state phase =
  let term kind i th =
    Printf.printf "CLOUD_STAGE2_STATE_TERM\t%s\t%s\t%d\t%d\t%d\t%s\n%!"
      phase kind i (List.length (hyp th)) (List.length (frees (concl th)))
      (hex (Native_foundation_export_audit.native_export_term (concl th))) in
  List.iteri (term "AXIOM") (axioms ());
  List.iteri (term "DEFINITION") (definitions ());
  List.iteri (term "REWRITE") (basic_rewrites ());
  List.iteri (fun i (n,a) -> Printf.printf "CLOUD_STAGE2_STATE_TYPE\t%s\t%d\t%s\t%d\n%!"
    phase i (hex n) a) (types ());
  List.iteri (fun i (n,t) -> Printf.printf "CLOUD_STAGE2_STATE_CONSTANT\t%s\t%d\t%s\t%s\n%!"
    phase i (hex n) (hex (Native_foundation_export_audit.native_export_type t))) (constants ());
  Printf.printf "CLOUD_STAGE2_STATE_END\t%s\t%d\t%d\t%d\t%d\t%d\n%!" phase
    (List.length (axioms ())) (List.length (definitions ()))
    (List.length (basic_rewrites ())) (List.length (types ())) (List.length (constants ()))

let registry phase expected =
  let units = List.sort String.compare (Dynlink.all_units ()) in
  if units <> List.sort_uniq String.compare expected
     || List.length units <> List.length expected
  then failwith ("unexpected Dynlink registry after " ^ phase);
  Printf.printf "STAGE2_UNITS\t%s\t%s\n%!" phase (String.concat "\t" units)

let () =
  Printexc.record_backtrace true;
  let loads = List.tl (Array.to_list Sys.argv) in
  if List.length loads <> 35 then failwith "expected 35 stage 2 units";
  let prior = Dynlink.main_program_units () in
  check_state ();
  registry "BASELINE" prior;
  emit_state "BASELINE";
  let load seen name =
    let path = "./" ^ String.lowercase_ascii name ^ ".cmo" in
    Printf.printf "STAGE2_LOADING\t%s\n%!" name;
    (try Dynlink.loadfile path with Dynlink.Error error ->
       failwith (name ^ ": " ^ Dynlink.error_message error));
    check_state ();
    registry name (name :: seen);
    name :: seen in
  ignore (List.fold_left load prior loads);
  emit_state "POSTAUDIT"
