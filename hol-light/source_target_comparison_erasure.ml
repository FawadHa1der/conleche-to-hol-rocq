(* Actual class comparison canonicalizes every scoped free variable.
   Equal erased parameter syntax therefore reuses the same executed
   comparison, without inferring execution from semantic equality. *)
open Con_leche;;
open Source_target_params;;
open Source_reading_bounds;;
let SOURCE_ERASE_FVAR_RANGE = prove
 (`!e. source_fvarRange(source_eraseFVarTys e)=source_fvarRange e`,
  MATCH_MP_TAC expr_INDUCT THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE] THEN MESON_TAC[]);;
let SOURCE_TARGET_CANON_ERASE = prove
 (`!e pfvs. source_fvarRange e<=LENGTH pfvs ==>
   source_targetCanonParams pfvs(source_eraseFVarTys e)=source_targetCanonParams pfvs e`,
  REWRITE_TAC[SOURCE_TARGET_CANON_PARAMS] THEN MATCH_MP_TAC expr_INDUCT THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;LE_SUC_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_nthOption(pfvs:kexpr list)i=SOME(EL i pfvs)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];
      ASM_REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS]];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE;UC_MAX_LE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE;UC_MAX_LE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE;UC_MAX_LE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE;UC_MAX_LE] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS];
    REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE] THEN MESON_TAC[]]);;
let SOURCE_TARGET_CANON_ERASE_EQUAL = prove
 (`!pfvs a b. source_eraseFVarTys a=source_eraseFVarTys b /\
   source_fvarRange a<=LENGTH pfvs ==> source_targetCanonParams pfvs a=source_targetCanonParams pfvs b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange b<=LENGTH(pfvs:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `source_fvarRange`(ASSUME `source_eraseFVarTys a=source_eraseFVarTys b`)) THEN
    REWRITE_TAC[SOURCE_ERASE_FVAR_RANGE] THEN ASM_MESON_TAC[];
    TRANS_TAC EQ_TRANS `source_targetCanonParams pfvs(source_eraseFVarTys a)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_TARGET_CANON_ERASE THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TARGET_CANON_ERASE THEN FIRST_ASSUM ACCEPT_TAC]]);;
let SOURCE_TARGET_PARAMS_ERASED_RIGHT = prove
 (`!xs r env d absM pfvs ys zs.
   MAP source_eraseFVarTys ys=MAP source_eraseFVarTys zs ==>
   source_targetParamsDefEq r env d absM pfvs xs ys=source_targetParamsDefEq r env d absM pfvs xs zs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TARGET_PARAMS_DEFEQ] THEN
    AP_TERM_TAC THEN ASM_MESON_TAC[MAP_EQ_NIL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `zs:kexpr list`(cases "list")) THEN
  REWRITE_TAC[MAP;distinctness "list";injectivity "list"] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_TARGET_PARAMS_DEFEQ] THEN
  SUBGOAL_THEN `source_bvarBound a0=source_bvarBound a0' /\ source_fvarRange a0=source_fvarRange a0'`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(AP_TERM `source_bvarBound`(ASSUME `source_eraseFVarTys a0=source_eraseFVarTys a0'`)) THEN
      REWRITE_TAC[SOURCE_ERASE_BVAR_BOUND];
      MP_TAC(AP_TERM `source_fvarRange`(ASSUME `source_eraseFVarTys a0=source_eraseFVarTys a0'`)) THEN
      REWRITE_TAC[SOURCE_ERASE_FVAR_RANGE]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `source_targetCanonParams pfvs a0=source_targetCanonParams pfvs a0'` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TARGET_CANON_ERASE_EQUAL THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th->if is_forall(concl th) then
   MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`d:num`;`absM:kexpr->kexpr`;`pfvs:kexpr list`;
    `a1:kexpr list`;`a1':kexpr list`]th) else failwith "parameter induction") THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->REWRITE_TAC[th]));;
let SOURCE_TARGET_CLASS_ERASED_RIGHT = prove
 (`!r env p tys pfvs us ds ls ys zs.
   MAP source_eraseFVarTys ys=MAP source_eraseFVarTys zs ==>
   source_targetClassMatch r env p tys pfvs us ds ls ys=source_targetClassMatch r env p tys pfvs us ds ls zs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TARGET_CLASS_MATCH] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TARGET_PARAMS_ERASED_RIGHT THEN
  FIRST_ASSUM ACCEPT_TAC);;
let source_target_comparison_erasure_theorems=[
 "SOURCE_ERASE_FVAR_RANGE",SOURCE_ERASE_FVAR_RANGE;
 "SOURCE_TARGET_CANON_ERASE",SOURCE_TARGET_CANON_ERASE;
 "SOURCE_TARGET_CANON_ERASE_EQUAL",SOURCE_TARGET_CANON_ERASE_EQUAL;
 "SOURCE_TARGET_PARAMS_ERASED_RIGHT",SOURCE_TARGET_PARAMS_ERASED_RIGHT;
 "SOURCE_TARGET_CLASS_ERASED_RIGHT",SOURCE_TARGET_CLASS_ERASED_RIGHT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET COMPARISON ERASURE VERIFIED] %s\n%!" name)source_target_comparison_erasure_theorems;;
