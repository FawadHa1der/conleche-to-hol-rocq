(* Canonical placeholder erasure commutes with the exact source
   specialization and has no effect on a closed reading. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_target_params;;
let SOURCE_ERASE_INSTANTIATE = prove
 (`!e a k. source_eraseFVarTys(source_inst1 a k e)=
   source_inst1(source_eraseFVarTys a)k(source_eraseFVarTys e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_INST1;SOURCE_REPLACE_FVARS] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS]) THEN MESON_TAC[]);;
let SOURCE_ERASE_SPECIALIZE = prove
 (`!args e. source_optionMap source_eraseFVarTys(source_instPisWith args e)=
   source_instPisWith(MAP source_eraseFVarTys args)(source_eraseFVarTys e)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_INST_PIS_WITH;SOURCE_OPTION_MAP];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_INST_PIS_WITH;SOURCE_OPTION_MAP;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN
  ASM_MESON_TAC[SOURCE_ERASE_INSTANTIATE;SOURCE_ERASE_FVAR_TYS]);;
let SOURCE_ERASE_CLOSED = prove
 (`!e. source_fvarRange e=0 ==> source_eraseFVarTys e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;LEVEL_MAX_ZERO;NOT_SUC] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_ERASE_CLOSEN = prove
 (`!e d k. source_closeN d k(source_eraseFVarTys e)=source_closeN d k e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_CLOSEN] THEN MESON_TAC[]);;
let source_canonical_erasure_theorems = [
 "SOURCE_ERASE_INSTANTIATE",SOURCE_ERASE_INSTANTIATE;
 "SOURCE_ERASE_SPECIALIZE",SOURCE_ERASE_SPECIALIZE;
 "SOURCE_ERASE_CLOSED",SOURCE_ERASE_CLOSED;
 "SOURCE_ERASE_CLOSEN",SOURCE_ERASE_CLOSEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CANONICAL ERASURE VERIFIED] %s\n%!" name)source_canonical_erasure_theorems;;
