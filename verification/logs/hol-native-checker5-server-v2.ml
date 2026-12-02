(* New warm parent only after the preceding exact cohort and export audit succeeded. *)
let () =
 let origin = Unix.getpid () in
 match Unix.fork () with
 | 0 ->
    let session_id = Unix.setsid () in
    let dir = "/Users/fawadhaider/code/codex-verification-of-con-leche-holight/.proof-native/hol-restoration-v1/checker5-session-v1" in
    let file name = Filename.concat dir name in
    List.iter (fun n -> if Sys.file_exists (file n) then failwith "NATIVE WARM: reused directory")
      ["server.pid";"queue";"baseline-units.txt";"active.pid";"session.log";"origin.txt"];
    let fd = Unix.openfile (file "session.log") [Unix.O_WRONLY;Unix.O_CREAT;Unix.O_EXCL] 0o600 in
    Unix.dup2 fd Unix.stdout;Unix.dup2 fd Unix.stderr;Unix.close fd;
    Native_session_entry.native_session_write_lines (file "origin.txt")
      [string_of_int origin; string_of_int (Unix.getpid ()); string_of_int session_id; "c6c5d046a55db69d3ea17b344c90e4b4d1960751bd04fd35"];
    Native_session_entry.native_session_write_lines (file "server.pid") [string_of_int (Unix.getpid ())];
    Native_session_entry.native_session_check_closed_state ();
    let units = List.sort String.compare (Dynlink.all_units ()) in
    Native_session_entry.native_session_write_lines (file "baseline-units.txt") units;
    Unix.mkfifo (file "queue") 0o600;
    let input = Unix.in_channel_of_descr (Unix.openfile (file "queue") [Unix.O_RDWR] 0o600) in
    Gc.compact ();
    Printf.printf "[NATIVE CHECKER5 BASELINE] units=%d nonce=%s\n%!" (List.length units) "c6c5d046a55db69d3ea17b344c90e4b4d1960751bd04fd35";
    let rec loop () =
      Printf.printf "[NATIVE CHECKER5 READY]\n%!";
      match input_line input with
      | "quit" -> exit 0
      | line ->
         let objects = Native_session_entry.native_session_objects line in
         (match Unix.fork () with
          | 0 ->
             ignore (Unix.setsid ());
             (try List.iter (fun p -> Dynlink.loadfile p; Native_session_entry.native_session_check_closed_state ()) objects;
                  Printf.printf "[NATIVE CHECKER5 PASS]\n%!"; exit 0
              with e -> Printf.printf "[NATIVE CHECKER5 FAIL] %s\n%s\n%!"
                          (Printexc.to_string e) (Printexc.get_backtrace ()); exit 1)
          | pid ->
             Native_session_entry.native_session_write_lines (file "active.pid") [string_of_int pid];
             let _, status = Unix.waitpid [] pid in Sys.remove (file "active.pid");
             (match status with
              | Unix.WEXITED n -> Printf.printf "[NATIVE CHECKER5 CHILD EXIT] %d\n%!" n
              | Unix.WSIGNALED n -> Printf.printf "[NATIVE CHECKER5 CHILD SIGNAL] %d\n%!" n
              | Unix.WSTOPPED n -> Printf.printf "[NATIVE CHECKER5 CHILD STOP] %d\n%!" n));
         loop ()
      | exception End_of_file -> exit 0
    in loop ()
 | pid -> Printf.printf "[NATIVE CHECKER5 SERVER STARTED] %d\n%!" pid
