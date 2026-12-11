(* Source-only compiler-libs CMI decoder candidate, OCaml 5.4.1.
   Intended as a child of the ONE Python metadata linux_job, using the exact
   source-pinned OCaml toplevel and compiler-libs closure. No helper compile
   job is required. This source has NOT been compiled or executed.

   Input uses bounded length-prefixed raw CMI bytes, not paths or normalized
   metadata. The decoder uses the installed Marshal decompressor and the
   exact Cmi_format.cmi_infos representation. This is the in-memory equivalent
   of Cmi_format.input_cmi after the checked magic, including compressed CMI
   headers. It neither opens artifact paths nor loads code from CMI files.
   Complete stdout is one JSON object. All errors escape and fail the job.
*)

let require p msg = if not p then invalid_arg msg
let max_file = 128 * 1024 * 1024
let max_count = 20000
let max_total = 512 * 1024 * 1024

let quote s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (fun c -> match c with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | c when Char.code c < 32 || Char.code c >= 127 ->
        Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"'; Buffer.contents b

let decimal s bound =
  require (String.length s > 0 && String.length s <= 10) "decimal width";
  String.iter (fun c -> require (c >= '0' && c <= '9') "decimal character") s;
  let n = int_of_string s in require (n >= 0 && n <= bound) "decimal bound"; n

let valid_name s =
  require (String.length s > 0 && String.length s <= 4096) "name length";
  String.iter (fun c -> require (Char.code c >= 32 && Char.code c < 127) "name ASCII") s

let frame raw pos =
  require (pos >= 0 && pos <= String.length raw - Marshal.header_size) "marshal header span";
  let size = Marshal.total_size (Bytes.unsafe_of_string raw) pos in
  require (size > 0 && size <= String.length raw - pos) "marshal frame span";
  pos + size

let decode raw =
  let magic_length = String.length Config.cmi_magic_number in
  require (String.length raw >= magic_length &&
           String.sub raw 0 magic_length = Config.cmi_magic_number) "CMI magic";
  let p1 = frame raw magic_length in
  let (name, sign : string * Types.signature_item list) = Marshal.from_string raw magic_length in
  let p2 = frame raw p1 in
  let crcs : Misc.crcs = Marshal.from_string raw p1 in
  let p3 = frame raw p2 in
  let flags : Cmi_format.pers_flags list = Marshal.from_string raw p2 in
  require (p3 = String.length raw) "trailing CMI bytes";
  let info : Cmi_format.cmi_infos =
    { cmi_name = name; cmi_sign = sign; cmi_crcs = crcs; cmi_flags = flags } in
  valid_name info.cmi_name;
  let seen = Hashtbl.create 64 in
  List.iter (fun (name, crc) -> valid_name name;
    require (not (Hashtbl.mem seen name)) "duplicate import";
    Hashtbl.add seen name ();
    Option.iter (fun digest -> require (String.length digest = 16) "import CRC width") crc)
    info.cmi_crcs;
  let self = Digest.substring raw 0 p1 in
  require (List.assoc_opt info.cmi_name info.cmi_crcs = Some (Some self)) "CMI self CRC";
  info, self

let () =
  require (Sys.ocaml_version = "5.4.1") "exact OCaml version required";
  require (Config.cmi_magic_number = "Caml1999I036") "exact CMI format required";
  require (input_line stdin = "HOL_STAGE2_RAW_CMI_V1") "input stream schema";
  let count = decimal (input_line stdin) max_count in
  require (count > 0) "empty CMI input";
  let rows = ref [] and total = ref 0 and names = Hashtbl.create 64 in
  for _ = 1 to count do
    let member = input_line stdin in valid_name member;
    require (not (Hashtbl.mem names member)) "duplicate artifact member";
    Hashtbl.add names member ();
    let size = decimal (input_line stdin) max_file in
    require (size > 0 && !total <= max_total - size) "complete raw input bound";
    total := !total + size;
    let raw = really_input_string stdin size in
    require (input_char stdin = '\n') "CMI frame terminator";
    let info, self = decode raw in
    let imports = List.map (fun (name, crc) ->
      "[" ^ quote name ^ "," ^
      (match crc with None -> "null" | Some x -> quote (Digest.to_hex x)) ^ "]") info.cmi_crcs in
    let row = "{\"member\":" ^ quote member ^
      ",\"raw_blake2b256\":" ^ quote (Digest.BLAKE256.to_hex (Digest.BLAKE256.string raw)) ^
      ",\"raw_bytes\":" ^ string_of_int size ^
      ",\"unit\":" ^ quote info.cmi_name ^
      ",\"self_crc\":" ^ quote (Digest.to_hex self) ^
      ",\"interface_imports\":[" ^ String.concat "," imports ^ "]}" in
    rows := row :: !rows
  done;
  require (input_char stdin = '\000') "complete stream terminator";
  (match input_char stdin with _ -> invalid_arg "trailing stream bytes" | exception End_of_file -> ());
  output_string stdout ("{\"schema\":\"hol_stage2_raw_cmi_decode_v1\",\"rows\":[" ^
                        String.concat "," (List.rev !rows) ^ "]}\n");
  flush stdout
