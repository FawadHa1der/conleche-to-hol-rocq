let () = match Unix.fork() with
| 0 ->
  ignore(Unix.setsid());
  let queue="/tmp/conleche-field-debug/decoder-projection-inputs-queue" in
  (try Unix.mkfifo queue 0o600 with Unix.Unix_error(Unix.EEXIST,_,_)->());
  let log=Unix.openfile "/tmp/conleche-field-debug/decoder-projection-inputs-debug.log" [Unix.O_WRONLY;Unix.O_CREAT;Unix.O_APPEND] 0o600 in
  Unix.dup2 log Unix.stdout;Unix.dup2 log Unix.stderr;Unix.close log;
  let input=Unix.in_channel_of_descr(Unix.openfile queue [Unix.O_RDWR] 0o600) in
  let rec loop()=
    Printf.printf "[DECODER PROJECTION INPUTS DEBUG READY]\n%!";
    match input_line input with
    | "quit" -> exit 0
    | line ->
       (match Unix.fork() with
        | 0 -> (try List.iter Dynlink.loadfile(List.filter((<>)"")(String.split_on_char ' ' line));
             Printf.printf "[DECODER PROJECTION INPUTS DEBUG PASS]\n%!";exit 0
           with e -> Printf.printf "[DECODER PROJECTION INPUTS DEBUG FAIL] %s\n%s\n%!" (Printexc.to_string e)(Printexc.get_backtrace());exit 1)
        | pid -> let ch=open_out "/tmp/conleche-field-debug/decoder-projection-inputs-active.pid" in output_string ch(string_of_int pid);close_out ch;
          ignore(Unix.waitpid [] pid);(try Sys.remove "/tmp/conleche-field-debug/decoder-projection-inputs-active.pid" with _->());loop())
  in let ch=open_out "/tmp/conleche-field-debug/decoder-projection-inputs-server.pid" in output_string ch(string_of_int(Unix.getpid()));close_out ch;
     let units=List.sort compare(Dynlink.all_units()) in
     let inv=open_out "/tmp/hol-decoder-projection-inputs-baseline-units.txt" in
     output_string inv(String.concat "\n" units);close_out inv;
     Printf.printf "[DECODER PROJECTION INPUTS BASELINE] %d\n%!" (List.length units);
     Printexc.record_backtrace true;Gc.compact();loop()
| pid -> Printf.printf "[DECODER PROJECTION INPUTS SERVER STARTED] %d\n%!" pid
