"""Generate inert process-control source templates from retained source helpers.
Repository bytes only; no operational module import or proof/tool invocation.
"""
import hashlib
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
DEST = ROOT/'verification/cloud/evidence/hol-dynamic-stage2-linux-source-v1/controls-v2'
OLD = ROOT/'verification/logs/hol-native-dynamic-restore-stage2-proof-admission-v1.ml'
source = OLD.read_bytes()
assert hashlib.sha256(source).hexdigest() == '6e16cdf65357dc6b24a13d0cf60e680870998b6036adcee68dcb0438297cbae0'
helpers = source.decode().split('(* No proof work until', 1)[0]
common = helpers + r'''
(* Inert SOURCE template. Replacing CONFIG is insufficient launch authority.
   The independent Linux supervisor must authenticate process start time,
   PGID=PID, executable and full origin/input lineage before writing any ACK.
   Do not reference this or another still-initializing control module. *)
@@CONFIG@@
let file name = Filename.concat directory name
let write name lines = native_session_write_lines (file name) lines
let deadline = Unix.gettimeofday () +. 1200.
let stable st = (st.Unix.st_dev,st.Unix.st_ino,st.Unix.st_kind,
  st.Unix.st_nlink,st.Unix.st_size,st.Unix.st_mtime,st.Unix.st_ctime)
let read_regular name =
  let path = file name in
  let before = Unix.lstat path in
  if before.Unix.st_kind <> Unix.S_REG || before.Unix.st_nlink <> 1 ||
     before.Unix.st_size < 1 || before.Unix.st_size > 4096
  then failwith "STAGE2 nonregular protocol input";
  let fd = Unix.openfile path [Unix.O_RDONLY;Unix.O_NONBLOCK] 0 in
  let input = Unix.in_channel_of_descr fd in
  Fun.protect ~finally:(fun () -> close_in_noerr input) (fun () ->
    let during = Unix.fstat fd in
    if stable during <> stable before then failwith "STAGE2 changed protocol input";
    let body = really_input_string input before.Unix.st_size in
    if body.[String.length body - 1] <> '\n'
    then failwith "STAGE2 incomplete protocol input";
    let result = String.split_on_char '\n' (String.sub body 0 (String.length body - 1)) in
    if stable (Unix.fstat fd) <> stable during || stable (Unix.lstat path) <> stable before
    then failwith "STAGE2 changed protocol input";
    result)
let rec wait name expected =
  if Unix.gettimeofday () > deadline then failwith "STAGE2 protocol deadline";
  if Sys.file_exists (file name) then
    (if read_regular name <> expected then failwith "STAGE2 bad exact acknowledgment")
  else (ignore (Unix.select [] [] [] 0.05); wait name expected)
let identity phase =
  [phase;string_of_int (Unix.getpid ());string_of_int (Unix.getppid ());nonce;request_digest]
let origin name phase =
  match read_regular name with
  | [p;pid;_ppid;n;d] when p=phase && n=nonce && d=request_digest ->
      let value = int_of_string pid in
      if value <= 0 || string_of_int value <> pid then failwith "STAGE2 noncanonical PID";
      value
  | _ -> failwith "STAGE2 bad origin identity"
let require_exit phase pid =
  match Unix.waitpid [] pid with
  | got,Unix.WEXITED 0 when got=pid ->
      write (phase ^ "-exit.txt") [string_of_int pid;"exit=0";nonce;request_digest]
  | _ -> failwith ("STAGE2 unsuccessful " ^ phase)
let registry name =
  let units = List.sort String.compare (Dynlink.all_units ()) in
  if List.sort_uniq String.compare units <> units then failwith "STAGE2 duplicate registry unit";
  write name units
let hex = Native_foundation_export_audit.native_export_hex
let emit_state phase =
  native_session_check_closed_state ();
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
'''

baseline = r'''
(* Linked last after the entire accepted342 object order and explicit Dynlink.
   No other unit imports this initializer's uninitialized global. *)
let () =
  Printexc.record_backtrace true;
  write "baseline-identity.txt" (identity "baseline");
  registry "baseline-units.txt";
  emit_state "BASELINE";
  wait "start.txt" [nonce;request_digest;string_of_int (Unix.getpid ())];
  flush_all ();
  match Unix.fork () with
  | 0 ->
      ignore (Unix.setsid ());
      (try List.iter (fun path -> Dynlink.loadfile path; native_session_check_closed_state ()) object_paths;
           write "stage2-complete.txt" (identity "stage2-complete"); exit 0
       with e -> Printf.eprintf "CLOUD_STAGE2_CHILD_FAILURE %s\n%s\n%!"
         (Printexc.to_string e) (Printexc.get_backtrace ()); exit 1)
  | child ->
      write "baseline-child.txt" [string_of_int child;nonce;request_digest];
      require_exit "stage2-child" child;
      write "baseline-complete.txt" (identity "baseline-complete")
'''

admission = r'''
(* First of exactly35 loads. There is no mathematical initialization before
   the supervisor observes this identity and releases the exact child ACK. *)
let () =
  if Unix.getppid () <> origin "baseline-identity.txt" "baseline"
  then failwith "STAGE2 wrong authenticated baseline parent";
  write "admission-identity.txt" (identity "admission");
  wait "admission-ack.txt" [nonce;request_digest;string_of_int (Unix.getpid ())];
  native_session_check_closed_state ();
  Printf.printf "CLOUD_STAGE2_ADMITTED\t%d\t%s\t%s\n%!" (Unix.getpid ()) nonce request_digest
'''

terminal = r'''
(* Last of exactly35 loads, after the unchanged exact export auditor.
   Only a bounded terminal observation/shutdown is accepted; no load queue. *)
let () =
  if Unix.getpid () <> origin "admission-identity.txt" "admission"
  then failwith "STAGE2 terminal started in unexpected proof child";
  flush_all ();
  match Unix.fork () with
  | 0 ->
      ignore (Unix.setsid ());
      (try write "terminal-identity.txt" (identity "terminal");
           registry "terminal-units.txt";
           emit_state "TERMINAL";
           write "terminal-ready.txt" (identity "terminal-ready");
           wait "shutdown.txt" [nonce;request_digest;string_of_int (Unix.getpid ())];
           write "terminal-complete.txt" (identity "terminal-complete"); exit 0
       with e -> Printf.eprintf "CLOUD_STAGE2_TERMINAL_FAILURE %s\n%s\n%!"
         (Printexc.to_string e) (Printexc.get_backtrace ()); exit 1)
  | terminal ->
      write "stage2-terminal-child.txt" [string_of_int terminal;nonce;request_digest];
      require_exit "terminal-child" terminal
'''

DEST.mkdir(exist_ok=True)
for name, body in [('native_dynamic_restore_stage2_linux_baseline.ml.in', baseline),
                   ('native_dynamic_restore_stage2_admission.ml.in', admission),
                   ('native_dynamic_restore_stage2_server.ml.in', terminal)]:
    with (DEST/name).open('x') as stream:
        stream.write(common+body)
print('Three inert process templates written; no compiled or runtime claims.')
