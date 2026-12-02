(* Audit only: reuses the actual source-derived foundation exports.
   Structural conclusion serialization is independent of pretty-printing.
   SHA256 of the complete output is recorded by the external runner. *)
open Hol_fast

let native_export_atom s = string_of_int (String.length s) ^ ":" ^ s
let rec native_export_type = function
  | Tyvar s -> "v" ^ native_export_atom s
  | Tyapp (s, args) ->
      "t" ^ native_export_atom s ^ "[" ^
      String.concat "" (List.map native_export_type args) ^ "]"
let rec native_export_term = function
  | Var (s,ty) -> "v" ^ native_export_atom s ^ native_export_type ty
  | Const (s,ty) -> "c" ^ native_export_atom s ^ native_export_type ty
  | Comb (f,x) -> "a(" ^ native_export_term f ^ ")(" ^ native_export_term x ^ ")"
  | Abs (x,t) -> "l(" ^ native_export_term x ^ ")(" ^ native_export_term t ^ ")"
let native_export_hex s =
  let b = Buffer.create (2 * String.length s) in
  String.iter (fun c -> Buffer.add_string b (Printf.sprintf "%02x" (Char.code c))) s;
  Buffer.contents b
let () =
  let f = Core_audit.foundation_theorems in
  let c = Checker_foundation.checker_foundation_theorems in
  if List.length f <> 342 || List.length c <> 74 then
    failwith "NATIVE FOUNDATION AUDIT: unexpected export count";
  let exports =
    List.map (fun (n,t) -> "foundation." ^ n,t) f @
    List.map (fun (n,t) -> "checker." ^ n,t) c in
  let names = List.map fst exports in
  if List.length (List.sort_uniq String.compare names) <> 416 then
    failwith "NATIVE FOUNDATION AUDIT: duplicate export";
  List.iter (fun (name,th) ->
    if hyp th <> [] then failwith ("NATIVE FOUNDATION AUDIT: open export " ^ name);
    Printf.printf "[NATIVE FOUNDATION EXPORT] %s %s\n%!"
      name (native_export_hex (native_export_term (concl th)))) exports;
  let actual = axioms () in
  if List.length actual <> 3 ||
     not (List.for_all (fun th -> hyp th = []) actual) ||
     not (List.for_all
       (fun expected -> List.exists (fun th -> aconv expected (concl th)) actual)
       Native_core_audit.native_core_expected_axioms)
  then failwith "NATIVE FOUNDATION AUDIT: unexpected axiom set";
  Printf.printf "[NATIVE FOUNDATION EXPORT AUDIT PASS] closed_exports=416 exactly_three_source_axioms=true\n%!"
