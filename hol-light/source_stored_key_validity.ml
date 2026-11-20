(* The finite carrier's endpoint validity is exactly self-relatedness of
   the truncated relation used by the actual constructor-row support. *)
open Con_leche;;
open Source_stored_key_access;;
open Source_recursive_frame_shift;;
let SOURCE_KEY_VALID_SELF = prove
 (`!k rel. (!rho rho'. rel rho rho' ==> rel rho rho /\ rel rho' rho') ==>
   source_keyValid k rel=(\sigma. source_dropRel k rel sigma sigma)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM;SOURCE_KEY_VALID;SOURCE_DROP_REL] THEN MESON_TAC[]);;
let source_stored_key_validity_theorems=["SOURCE_KEY_VALID_SELF",SOURCE_KEY_VALID_SELF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED KEY VALIDITY VERIFIED] %s\n%!" name)source_stored_key_validity_theorems;;
