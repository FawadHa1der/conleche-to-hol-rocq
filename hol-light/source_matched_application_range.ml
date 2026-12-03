(* Matching the exact placeholder application bounds every free-variable
   index used by that application, independently of variable annotations. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_nest_syntax;;
let SOURCE_PH_APP_FVAR_RANGE = prove
 (`!n b e name us. source_phApp b e n=SOME(name,us) ==> source_fvarRange e<=b+n`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_PH_APP;distinctness "option";SOURCE_FVARRANGE;ADD_CLAUSES;LE_0];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fvarRange a0<=b+n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`b:num`;`a0:kexpr`;`name:kname`;`us:klevel list`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;ADD_CLAUSES;LE_SUC;LE;LE_REFL]);;
let SOURCE_APP_HOLE_FVAR_RANGE = prove
 (`!g b n e h. source_appHole g b n e=SOME h ==> source_fvarRange e<=b+n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_APP_HOLE;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:kname#klevel list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`n:num`;`b:num`;`e:kexpr`;`FST(q:kname#klevel list)`;`SND(q:kname#klevel list)`]SOURCE_PH_APP_FVAR_RANGE) THEN
  ASM_REWRITE_TAC[PAIR]);;
let source_matched_application_range_theorems=[
 "SOURCE_PH_APP_FVAR_RANGE",SOURCE_PH_APP_FVAR_RANGE;
 "SOURCE_APP_HOLE_FVAR_RANGE",SOURCE_APP_HOLE_FVAR_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MATCHED APPLICATION RANGE VERIFIED] %s\n%!" name)source_matched_application_range_theorems;;
