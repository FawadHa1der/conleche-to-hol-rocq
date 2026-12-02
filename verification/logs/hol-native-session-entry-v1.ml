(* Native proof-session control only. No new HOL axiom or theorem oracle.
   The Python admission runner pins every initial object and this source.
   A failed initial load exits without advertising an accepted baseline. *)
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

let native_session_read_lines path =
  let ic = open_in path in
  Fun.protect ~finally:(fun () -> close_in_noerr ic)
    (fun () ->
      let rec loop acc = match input_line ic with
        | line -> loop (line :: acc)
        | exception End_of_file -> List.rev acc
      in loop [])

let native_session_write_lines path lines =
  let oc = open_out_gen [Open_wronly;Open_creat;Open_excl;Open_text] 0o600 path in
  Fun.protect ~finally:(fun () -> close_out_noerr oc)
    (fun () -> List.iter (fun line -> output_string oc line; output_char oc '\n') lines)

let native_session_objects line =
  let paths = String.split_on_char '\t' line in
  if paths = [] || List.exists (fun p -> p = "" || Filename.is_relative p) paths
  then failwith "NATIVE SESSION: expected absolute object paths";
  paths

let () =
  Printexc.record_backtrace true;
  if Array.length Sys.argv <> 2 then failwith "NATIVE SESSION: expected one session directory";
  let dir = Sys.argv.(1) in
  if Filename.is_relative dir then failwith "NATIVE SESSION: relative directory";
  let file name = Filename.concat dir name in
  if Sys.file_exists (file "server.pid") || Sys.file_exists (file "queue") ||
     Sys.file_exists (file "baseline-units.txt") || Sys.file_exists (file "active.pid")
  then failwith "NATIVE SESSION: session directory already used";
  native_session_check_closed_state ();
  let initial = native_session_read_lines (file "initial-objects.txt") in
  List.iter (fun p ->
    if p = "" || Filename.is_relative p then failwith "NATIVE SESSION: bad initial path";
    Printf.printf "[NATIVE SESSION LOAD] %s\n%!" p;
    Dynlink.loadfile p;
    native_session_check_closed_state ()) initial;
  let units = List.sort String.compare (Dynlink.all_units ()) in
  native_session_write_lines (file "baseline-units.txt") units;
  Unix.mkfifo (file "queue") 0o600;
  let input = Unix.in_channel_of_descr (Unix.openfile (file "queue") [Unix.O_RDWR] 0o600) in
  native_session_write_lines (file "server.pid") [string_of_int (Unix.getpid ())];
  Gc.compact ();
  Printf.printf "[NATIVE SESSION BASELINE] units=%d initial_objects=%d\n%!"
    (List.length units) (List.length initial);
  let rec loop () =
    Printf.printf "[NATIVE SESSION READY]\n%!";
    match input_line input with
    | "quit" -> ()
    | line ->
       let objects = native_session_objects line in
       (match Unix.fork () with
        | 0 ->
           ignore (Unix.setsid ());
           (try
              List.iter (fun p -> Dynlink.loadfile p; native_session_check_closed_state ()) objects;
              Printf.printf "[NATIVE SESSION PASS]\n%!";
              exit 0
            with e ->
              Printf.printf "[NATIVE SESSION FAIL] %s\n%s\n%!"
                (Printexc.to_string e) (Printexc.get_backtrace ());
              exit 1)
        | pid ->
           native_session_write_lines (file "active.pid") [string_of_int pid];
           let _, status = Unix.waitpid [] pid in
           Sys.remove (file "active.pid");
           (match status with
            | Unix.WEXITED n -> Printf.printf "[NATIVE SESSION CHILD EXIT] %d\n%!" n
            | Unix.WSIGNALED n -> Printf.printf "[NATIVE SESSION CHILD SIGNAL] %d\n%!" n
            | Unix.WSTOPPED n -> Printf.printf "[NATIVE SESSION CHILD STOP] %d\n%!" n));
       loop ()
    | exception End_of_file -> ()
  in loop ()
