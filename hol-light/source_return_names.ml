(* Return-argument name support ignores annotations and is invariant under
   fresh-variable telescope opening, in both directions. *)
open Con_leche;;
open Source_erased_return_shape;;
let SOURCE_DROP_MAP = prove
 (`!xs:A list. !f:A->B. !n. source_drop n(MAP f xs)=MAP f(source_drop n xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_DROP;MAP] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MAP]);;
let SOURCE_ERASE_RESOLVES = prove
 (`!e support. source_constsResolve support e ==> source_constsResolve support(source_eraseFVarTys e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_CONSTS_RESOLVE] THEN
  MESON_TAC[]);;
let SOURCE_ERASE_RESOLVE_FRESH = prove
 (`!e support v A k.
   source_constsResolve support(source_eraseFVarTys(source_inst1(EFVar v A)k e)) <=>
   source_constsResolve support(source_eraseFVarTys e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_INST1;SOURCE_CONSTS_RESOLVE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CONSTS_RESOLVE]) THEN
  ASM_MESON_TAC[SOURCE_ERASE_FVAR_TYS]);;
let SOURCE_RETURN_NAMES = new_definition
 `source_returnNames support np e <=>
  ALL(\a. source_constsResolve support(source_eraseFVarTys a))(source_drop np(getAppArgs(source_piResult e)))`;;
let SOURCE_RETURN_NAMES_FRESH_OPEN = prove
 (`!e support np v A k. source_returnNames support np(source_inst1(EFVar v A)k e) <=>
   source_returnNames support np e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  REWRITE_TAC[SOURCE_RETURN_NAMES] THEN
  SIMP_TAC[SOURCE_PI_RESULT_NONPI;SOURCE_NONPI_OPEN;distinctness "kexpr"] THEN
  REWRITE_TAC[SOURCE_FVAR_INST_APP_ARGS;SOURCE_DROP_MAP;ALL_MAP;o_DEF;SOURCE_ERASE_RESOLVE_FRESH] THEN
  ASM_REWRITE_TAC[SOURCE_INST1;SOURCE_PI_RESULT] THEN ASM_MESON_TAC[SOURCE_RETURN_NAMES]);;
let SOURCE_OPEN_PIS_RETURN_NAMES = prove
 (`!n e d vars tail support np. source_openPisAtFvars n e d=SOME(vars,tail) ==>
   (source_returnNames support np tail <=> source_returnNames support np e)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_returnNames support np tail <=>
    source_returnNames support np(source_inst1(EFVar d A)0 B)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`SUC d`;`more:kexpr list`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_RETURN_NAMES_FRESH_OPEN;SOURCE_RETURN_NAMES;SOURCE_PI_RESULT]]);;
let SOURCE_CHECKED_CTOR_RETURN_NAMES = prove
 (`!support c lps np ni cv nf.
   source_ctorReturnChecked support c lps np ni cv nf ==>
   ?pvars after. source_openPisAtFvars np(cv_type cv)0=SOME(pvars,after) /\ source_returnNames support np after`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`pvars:kexpr list`;`after:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_piResult body=body` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PI_RESULT_NONPI THEN ASM_MESON_TAC[getAppFn;distinctness "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `source_returnNames support np body` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RETURN_NAMES;GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_ERASE_RESOLVES];
    ASM_MESON_TAC[SOURCE_OPEN_PIS_RETURN_NAMES]]);;
let source_return_names_theorems=[
 "SOURCE_DROP_MAP",SOURCE_DROP_MAP;
 "SOURCE_ERASE_RESOLVES",SOURCE_ERASE_RESOLVES;
 "SOURCE_ERASE_RESOLVE_FRESH",SOURCE_ERASE_RESOLVE_FRESH;
 "SOURCE_RETURN_NAMES_FRESH_OPEN",SOURCE_RETURN_NAMES_FRESH_OPEN;
 "SOURCE_OPEN_PIS_RETURN_NAMES",SOURCE_OPEN_PIS_RETURN_NAMES;
 "SOURCE_CHECKED_CTOR_RETURN_NAMES",SOURCE_CHECKED_CTOR_RETURN_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RETURN NAMES VERIFIED] %s\n%!" name)source_return_names_theorems;;
