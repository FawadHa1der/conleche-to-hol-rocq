(* G04 source candidate: one bounded raw-byte CMI batch inside metadata job38.
   No paths are accepted or opened. No CMI-supplied code is applied. Exact
   OCaml5.4.1 Marshal handles compressed headers after allocation checks.
   The parent pins this source, toplevel, compiler-libs and native closure.
   This source has not been compiled or evaluated during source preparation. *)

let require p msg = if not p then invalid_arg msg
let max_file = 16 * 1024 * 1024
let max_total = 256 * 1024 * 1024
let max_expanded = 128 * 1024 * 1024
let max_objects = 1000000
let max_count = 20000
let max_imports = 100000
let max_output = 8 * 1024 * 1024

let capped_line channel maximum =
  let buffer = Buffer.create (min maximum 128) in
  let rec loop () =
    let c = input_char channel in
    if c = '\n' then Buffer.contents buffer else begin
      require (Buffer.length buffer < maximum) "line header bound";
      require (Char.code c >= 32 && Char.code c < 127) "line header ASCII";
      Buffer.add_char buffer c; loop ()
    end
  in loop ()

let decimal s bound =
  require (String.length s > 0 && String.length s <= 10) "decimal width";
  let n = ref 0 in
  String.iter (fun c ->
    require (c >= '0' && c <= '9') "decimal character";
    let digit = Char.code c - 48 in
    require (!n <= (bound - digit) / 10) "decimal bound";
    n := !n * 10 + digit) s;
  require (!n <= bound) "decimal bound"; !n

let span raw pos length =
  require (pos >= 0 && length >= 0 && pos <= String.length raw &&
           length <= String.length raw - pos) "raw byte span"

let bounded_uint raw pos width bound =
  span raw pos width;
  let n = ref 0 in
  for i = pos to pos + width - 1 do
    let byte = Char.code raw.[i] in
    require (byte <= bound && !n <= (bound - byte) / 256) "integer allocation bound";
    n := !n * 256 + byte
  done; !n

let frame raw pos =
  span raw pos 4;
  let magic = String.sub raw pos 4 in
  let header, length, expanded, objects, heap_words =
    if magic = "\132\149\166\190" then begin
      span raw pos 20;
      let length = bounded_uint raw (pos + 4) 4 max_expanded in
      let objects = bounded_uint raw (pos + 8) 4 max_objects in
      ignore (bounded_uint raw (pos + 12) 4 (max_expanded / 4));
      let words = bounded_uint raw (pos + 16) 4 (max_expanded / 8) in
      20, length, length, objects, words
    end else if magic = "\132\149\166\191" then begin
      span raw pos 32;
      require (bounded_uint raw (pos + 4) 4 0 = 0) "reserved big header";
      let length = bounded_uint raw (pos + 8) 8 max_expanded in
      let objects = bounded_uint raw (pos + 16) 8 max_objects in
      let words = bounded_uint raw (pos + 24) 8 (max_expanded / 8) in
      32, length, length, objects, words
    end else if magic = "\132\149\166\189" then begin
      span raw pos 5;
      let header = Char.code raw.[pos + 4] in
      require (header >= 10 && header <= 55) "compressed header size/reserved bits";
      span raw pos header;
      let cursor = ref (pos + 5) in
      let vlq bound =
        let n = ref 0 and finished = ref false and count = ref 0 in
        while not !finished do
          require (!cursor < pos + header && !count < 10) "compressed VLQ bound";
          let byte = Char.code raw.[!cursor] in
          incr cursor; incr count;
          let low = byte land 127 in
          require (low <= bound && !n <= (bound - low) / 128) "compressed allocation bound";
          n := !n * 128 + low;
          finished := byte land 128 = 0
        done; !n
      in
      let length = vlq max_file in
      let expanded = vlq max_expanded in
      let objects = vlq max_objects in
      ignore (vlq (max_expanded / 4));
      let words = vlq (max_expanded / 8) in
      require (!cursor = pos + header) "compressed header trailing bytes";
      header, length, expanded, objects, words
    end else invalid_arg "Marshal magic"
  in
  require (length > 0 && expanded > 0) "empty Marshal payload";
  span raw (pos + header) length;
  let total = header + length in
  require (Marshal.total_size (Bytes.unsafe_of_string raw) pos = total) "runtime/header length mismatch";
  pos + total, expanded, objects, heap_words * 8

let block value tag size =
  require (Obj.is_block value && Obj.tag value = tag && Obj.size value = size) "decoded record shape"

let string_value value =
  require (Obj.is_block value && Obj.tag value = Obj.string_tag) "decoded string shape";
  (Obj.obj value : string)

let ascii s bound =
  require (String.length s > 0 && String.length s <= bound) "string length";
  String.iter (fun c -> require (Char.code c >= 32 && Char.code c < 127) "string ASCII") s

let unit_name value =
  let s = string_value value in ascii s 4096;
  require (s.[0] >= 'A' && s.[0] <= 'Z') "unit initial";
  String.iter (fun c -> require ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
     (c >= '0' && c <= '9') || c = '_') "unit character") s; s

module Physical = Hashtbl.Make(struct
  type t = Obj.t
  let equal a b = a == b
  let hash value = Hashtbl.hash value
end)

let iter_list limit f initial =
  let value = ref initial and count = ref 0 and seen = Physical.create 64 in
  while not (Obj.is_int !value && (Obj.obj !value : int) = 0) do
    require (!count < limit && not (Physical.mem seen !value)) "decoded list cycle/size";
    block !value 0 2; Physical.add seen !value (); incr count;
    f (Obj.field !value 0); value := Obj.field !value 1
  done

let quote s =
  let buffer = Buffer.create (String.length s + 2) in
  Buffer.add_char buffer '"';
  String.iter (fun c -> match c with
    | '"' -> Buffer.add_string buffer "\\\""
    | '\\' -> Buffer.add_string buffer "\\\\"
    | c when Char.code c < 32 || Char.code c >= 127 ->
        Buffer.add_string buffer (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char buffer c) s;
  Buffer.add_char buffer '"'; Buffer.contents buffer

let add buffer value =
  require (String.length value <= max_output - Buffer.length buffer) "complete stdout bound";
  Buffer.add_string buffer value

let decode raw =
  require (String.length raw >= 12 && String.sub raw 0 12 = Config.cmi_magic_number) "CMI magic";
  let p1, e1, o1, h1 = frame raw 12 in
  let p2, e2, o2, h2 = frame raw p1 in
  let p3, e3, o3, h3 = frame raw p2 in
  require (p3 = String.length raw && e1 + e2 + e3 <= max_expanded &&
           o1 + o2 + o3 <= max_objects && h1 + h2 + h3 <= max_expanded) "total CMI allocation/trailing bound";
  (* Same three-frame order as Cmi_format.input_cmi; Obj shapes are checked
     before interpreting decoded values. No arbitrary decoded function runs. *)
  let header : Obj.t = Marshal.from_string raw 12 in
  block header 0 2; let name = unit_name (Obj.field header 0) in
  let imports : Obj.t = Marshal.from_string raw p1 in
  let flags : Obj.t = Marshal.from_string raw p2 in
  iter_list 1000 (fun flag ->
    if Obj.is_int flag then require ((Obj.obj flag : int) = 0 || (Obj.obj flag : int) = 1) "flag tag"
    else block flag 0 1) flags;
  let rows = ref [] and names = Hashtbl.create 64 in
  iter_list max_imports (fun row ->
    block row 0 2;
    let imported = unit_name (Obj.field row 0) in
    require (not (Hashtbl.mem names imported)) "duplicate imported unit";
    let value = Obj.field row 1 in
    let crc = if Obj.is_int value then begin
      require ((Obj.obj value : int) = 0) "CRC option tag"; None
    end else begin
      block value 0 1;
      let digest = string_value (Obj.field value 0) in
      require (String.length digest = 16) "CRC byte width"; Some digest
    end in
    Hashtbl.add names imported crc; rows := (imported, crc) :: !rows) imports;
  let self = Digest.substring raw 0 p1 in
  require (Hashtbl.find_opt names name = Some (Some self)) "serialized CMI self CRC";
  name, self, List.rev !rows

let () =
  require (Sys.ocaml_version = "5.4.1" && Config.cmi_magic_number = "Caml1999I036") "exact OCaml5.4.1";
  require (capped_line stdin 64 = "HOL_STAGE2_RAW_CMI_V2") "raw stream schema";
  let count = decimal (capped_line stdin 10) max_count in require (count > 0) "empty batch";
  let output = Buffer.create 4096 and total = ref 0 and members = Hashtbl.create 64 in
  add output "{\"schema\":\"hol_stage2_raw_cmi_decode_v2\",\"rows\":[";
  for index = 1 to count do
    let member = capped_line stdin 4096 in ascii member 4096;
    require (not (Hashtbl.mem members member)) "duplicate artifact member"; Hashtbl.add members member ();
    let size = decimal (capped_line stdin 10) max_file in
    require (size > 0 && !total <= max_total - size) "complete input bytes bound";
    total := !total + size;
    let raw = really_input_string stdin size in require (input_char stdin = '\n') "raw frame terminator";
    let name, self, imports = decode raw in
    if index > 1 then add output ",";
    add output ("{\"member\":" ^ quote member ^ ",\"raw_blake2b256\":" ^
      quote (Digest.BLAKE256.to_hex (Digest.BLAKE256.string raw)) ^ ",\"raw_bytes\":" ^
      string_of_int size ^ ",\"unit\":" ^ quote name ^ ",\"self_crc\":" ^
      quote (Digest.to_hex self) ^ ",\"interface_imports\":[");
    List.iteri (fun i (imported, crc) ->
      if i > 0 then add output ",";
      add output ("[" ^ quote imported ^ "," ^
        (match crc with None -> "null" | Some d -> quote (Digest.to_hex d)) ^ "]")) imports;
    add output "]}";
    Gc.full_major ()
  done;
  require (input_char stdin = '\000') "stream terminator";
  (match input_char stdin with _ -> invalid_arg "trailing stream bytes" | exception End_of_file -> ());
  add output "]}\n";
  output_string stdout (Buffer.contents output); flush stdout
