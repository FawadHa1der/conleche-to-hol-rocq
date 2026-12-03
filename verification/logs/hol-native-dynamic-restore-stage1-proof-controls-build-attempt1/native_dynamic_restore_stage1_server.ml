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

let native_session_objects line =
  let paths = String.split_on_char '\t' line in
  if paths = [] || List.exists (fun p -> p = "" || Filename.is_relative p) paths
  then failwith "NATIVE SESSION: expected absolute object paths";
  paths

(* New warm parent only after the preceding exact cohort and export audit succeeded. *)
let () =
 let origin = Unix.getpid () in
 match Unix.fork () with
 | 0 ->
    let session_id = Unix.setsid () in
    let dir = "/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/hol-restoration-v1/dynamic-restore-stage1-proof-session-v1" in
    let file name = Filename.concat dir name in
    List.iter (fun n -> if Sys.file_exists (file n) then failwith "NATIVE WARM: reused directory")
      ["server.pid";"queue";"baseline-units.txt";"active.pid";"session.log";"origin.txt"];
    let fd = Unix.openfile (file "session.log") [Unix.O_WRONLY;Unix.O_CREAT;Unix.O_EXCL] 0o600 in
    Unix.dup2 fd Unix.stdout;Unix.dup2 fd Unix.stderr;Unix.close fd;
    native_session_write_lines (file "origin.txt")
      [string_of_int origin; string_of_int (Unix.getpid ()); string_of_int session_id; "8703b9268898b0c9125fa0449ac565f2b7bbcd8dcc816d88"];
    native_session_write_lines (file "server.pid") [string_of_int (Unix.getpid ())];
    native_session_check_closed_state ();
    let units = List.sort String.compare (Dynlink.all_units ()) in
    native_session_write_lines (file "baseline-units.txt") units;
    Unix.mkfifo (file "queue") 0o600;
    let input = Unix.in_channel_of_descr (Unix.openfile (file "queue") [Unix.O_RDWR] 0o600) in
    Gc.compact ();
    Printf.printf "[NATIVE DYNAMIC RESTORE STAGE1 BASELINE] units=%d nonce=%s\n%!" (List.length units) "8703b9268898b0c9125fa0449ac565f2b7bbcd8dcc816d88";
    let rec loop () =
      Printf.printf "[NATIVE DYNAMIC RESTORE STAGE1 READY]\n%!";
      match input_line input with
      | "quit" -> exit 0
      | line ->
         let objects = native_session_objects line in
         (match Unix.fork () with
          | 0 ->
             ignore (Unix.setsid ());
             (try List.iter (fun p -> Dynlink.loadfile p; native_session_check_closed_state ()) objects;
                  Printf.printf "[NATIVE DYNAMIC RESTORE STAGE1 PASS]\n%!"; exit 0
              with e -> Printf.printf "[NATIVE DYNAMIC RESTORE STAGE1 FAIL] %s\n%s\n%!"
                          (Printexc.to_string e) (Printexc.get_backtrace ()); exit 1)
          | pid ->
             native_session_write_lines (file "active.pid") [string_of_int pid];
             let _, status = Unix.waitpid [] pid in Sys.remove (file "active.pid");
             (match status with
              | Unix.WEXITED n -> Printf.printf "[NATIVE DYNAMIC RESTORE STAGE1 CHILD EXIT] %d\n%!" n
              | Unix.WSIGNALED n -> Printf.printf "[NATIVE DYNAMIC RESTORE STAGE1 CHILD SIGNAL] %d\n%!" n
              | Unix.WSTOPPED n -> Printf.printf "[NATIVE DYNAMIC RESTORE STAGE1 CHILD STOP] %d\n%!" n));
         loop ()
      | exception End_of_file -> exit 0
    in loop ()
 | pid -> Printf.printf "[NATIVE DYNAMIC RESTORE STAGE1 SERVER STARTED] %d\n%!" pid
