(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_block_formers;;
open Source_declaration_checks;;
open Source_knot;;
open Source_literal_checked;;
open Source_projection_input_support;;

let SOURCE_ANYFUEL_CHECKED_FORMER_PROJECTION_SUPPORT = prove
 (`!mode anyFuel env p isRec out cvs p1 cv. source_projectionNames env /\
   source_checkBlockInds(source_pureKnot mode anyFuel)env p isRec=INR(out,cvs,p1) /\
   source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T ==> source_termProjections env(cv_type cv)`,
  MESON_TAC[SOURCE_ANYFUEL_CHECKED_CONSTANT_PROJECTION_SUPPORT;SOURCE_BLOCK_INDS_TABLES]);;

let SOURCE_ANYFUEL_CHECKED_CONSTANT_PROJECTION_SUPPORT = prove
 (`!mode anyFuel env out cv. source_projectionNames env /\ env_tables out=env_tables env /\
   source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T ==> source_termProjections env(cv_type cv)`,
  REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_CORE] THEN MESON_TAC[SOURCE_KNOT_PROJECTION_SUPPORT]);;
let source_anyfuel_projection_input_support_theorems=[
 "SOURCE_ANYFUEL_CHECKED_FORMER_PROJECTION_SUPPORT",SOURCE_ANYFUEL_CHECKED_FORMER_PROJECTION_SUPPORT;
 "SOURCE_ANYFUEL_CHECKED_CONSTANT_PROJECTION_SUPPORT",SOURCE_ANYFUEL_CHECKED_CONSTANT_PROJECTION_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_projection_input_support_theorems;;
