(* The session entry initializer remains inside its queue loop. These exact
   pure helpers are copied from the accepted source rather than imported from
   its uninitialized global; no axiom or theorem oracle is added. *)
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

let native_session_write_lines path lines =
  let oc = open_out_gen [Open_wronly;Open_creat;Open_excl;Open_text] 0o600 path in
  Fun.protect ~finally:(fun () -> close_out_noerr oc)
    (fun () -> List.iter (fun line -> output_string oc line; output_char oc '\n') lines)

(* No proof work until the external runner authenticates this child and acknowledges. *)
let () =
  let pid = Unix.getpid () in
  let ppid = Unix.getppid () in
  (* OCaml Unix has no getpgrp in the retained interface. The host must
     independently authenticate actual PGID=PID before acknowledgment. *)
  let expected_pgid = pid in
  if ppid <> 78987 then failwith "NATIVE ADMISSION: wrong parent";
  native_session_write_lines "/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/hol-restoration-v1/dynamic-restore-stage1-proof-request-v1/child-identity.txt"
    [string_of_int pid; string_of_int ppid; "expected_pgid=" ^ string_of_int expected_pgid; "8703b9268898b0c9125fa0449ac565f2b7bbcd8dcc816d88"];
  let input = open_in "/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/hol-restoration-v1/dynamic-restore-stage1-proof-request-v1/ack" in
  let ack = Fun.protect ~finally:(fun () -> close_in_noerr input) (fun () -> input_line input) in
  if ack <> "8703b9268898b0c9125fa0449ac565f2b7bbcd8dcc816d88" ^ ":" ^ string_of_int pid then failwith "NATIVE ADMISSION: bad acknowledgment";
  native_session_check_closed_state ();
  Printf.printf "[NATIVE DYNAMIC RESTORE STAGE1 ADMITTED] %d %s\n%!" pid "8703b9268898b0c9125fa0449ac565f2b7bbcd8dcc816d88"
