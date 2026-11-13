(* Closing annotations loses no return-argument dependency information:
   erased name support and closed reading support coincide exactly. *)
open Con_leche;;
open Source_return_reading;;
let SOURCE_RESOLVED_CLOSE_ERASE = prove
 (`!e env d k. source_constsResolve env(source_closeN d k e) <=>
   source_constsResolve env(source_eraseFVarTys e)`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[SOURCE_CLOSEN;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_CONSTS_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_RETURN_NAMES_READING_IFF = prove
 (`!env d body. source_nestResHead body ==>
   (ALL(source_constsResolve env)(MAP(source_readAt d)(getAppArgs body)) <=> source_returnNames env 0 body)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_piResult body=body` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_RES_PI_RESULT];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_RETURN_NAMES;SOURCE_DROP_ZERO;ALL_MAP;o_DEF;SOURCE_READ_AT;SOURCE_RESOLVED_CLOSE_ERASE]);;
let source_return_reading_reflect_theorems=[
 "SOURCE_RESOLVED_CLOSE_ERASE",SOURCE_RESOLVED_CLOSE_ERASE;
 "SOURCE_RETURN_NAMES_READING_IFF",SOURCE_RETURN_NAMES_READING_IFF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RETURN READING REFLECT VERIFIED] %s\n%!" name)source_return_reading_reflect_theorems;;
