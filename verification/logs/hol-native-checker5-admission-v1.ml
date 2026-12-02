(* No proof work until the external runner authenticates this child and acknowledges. *)
let () =
  let pid = Unix.getpid () in
  let ppid = Unix.getppid () in
  let pgid = Unix.getpgrp () in
  if ppid <> 79117 || pgid <> pid then failwith "NATIVE ADMISSION: wrong parent/group";
  Native_session_entry.native_session_write_lines "/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/hol-restoration-v1/checker5-request-v1/child-identity.txt"
    [string_of_int pid; string_of_int ppid; string_of_int pgid; "c6c5d046a55db69d3ea17b344c90e4b4d1960751bd04fd35"];
  let input = open_in "/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/hol-restoration-v1/checker5-request-v1/ack" in
  let ack = Fun.protect ~finally:(fun () -> close_in_noerr input) (fun () -> input_line input) in
  if ack <> "c6c5d046a55db69d3ea17b344c90e4b4d1960751bd04fd35" ^ ":" ^ string_of_int pid then failwith "NATIVE ADMISSION: bad acknowledgment";
  Native_session_entry.native_session_check_closed_state ();
  Printf.printf "[NATIVE CHECKER5 ADMITTED] %d %s\n%!" pid "c6c5d046a55db69d3ea17b344c90e4b4d1960751bd04fd35"
