(* Fresh Linux bootstrap evidence. No axiom or definition is introduced here. *)
open Hol_fast

let atom s = string_of_int (String.length s) ^ ":" ^ s
let rec encode_type ty =
  if is_vartype ty then "v" ^ atom (dest_vartype ty)
  else let name,args = dest_type ty in
    "t" ^ atom name ^ string_of_int (List.length args) ^ "[" ^
    String.concat "" (List.map encode_type args) ^ "]"
let rec encode_term tm =
  if is_var tm then let n,t = dest_var tm in "V" ^ atom n ^ encode_type t
  else if is_const tm then let n,t = dest_const tm in "C" ^ atom n ^ encode_type t
  else if is_comb tm then let f,x = dest_comb tm in "A" ^ encode_term f ^ encode_term x
  else let v,b = dest_abs tm in "L" ^ encode_term v ^ encode_term b
let hex s =
  String.concat "" (List.init (String.length s) (fun i -> Printf.sprintf "%02x" (Char.code s.[i])))
let emit_term kind i th =
  Printf.printf "CLOUD_HOL_TERM\t%s\t%d\t%d\t%d\t%s\n%!"
    kind i (List.length (hyp th)) (List.length (frees (concl th))) (hex (encode_term (concl th)));
  List.iteri (fun j h -> Printf.printf "CLOUD_HOL_HYP\t%s\t%d\t%d\t%s\n%!"
    kind i j (hex (encode_term h))) (hyp th)
let () =
  let proof = REFL (parse_term "\\x:bool. x") in
  if hyp proof <> [] || frees (concl proof) <> [] ||
     not (aconv (concl proof) (parse_term "(\\x:bool. x) = (\\x:bool. x)"))
  then failwith "CLOUD HOL closed reflexivity audit failed";
  let axs = axioms () and defs = definitions () and rewrites = basic_rewrites () in
  if List.length axs <> 3 || List.length defs <> 112 || List.length rewrites <> 34
  then failwith "CLOUD HOL core registry differs from historical bootstrap";
  List.iteri (emit_term "AXIOM") axs;
  List.iteri (emit_term "DEFINITION") defs;
  List.iteri (emit_term "REWRITE") rewrites;
  emit_term "PROOF" 0 proof;
  List.iteri (fun i (n,arity) -> Printf.printf "CLOUD_HOL_TYPE\t%d\t%s\t%d\n%!" i (hex n) arity) (types ());
  List.iteri (fun i (n,ty) -> Printf.printf "CLOUD_HOL_CONSTANT\t%d\t%s\t%s\n%!" i (hex n) (hex (encode_type ty))) (constants ());
  Printf.printf "CLOUD_HOL_BOOTSTRAP_PASS axioms=3 definitions=112 rewrites=34 closed_reflexivity=true\n%!"
