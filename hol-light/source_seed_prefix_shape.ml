(* The exact placeholder-prefix matcher determines the erased syntax,
   so a restored seed can recover the original member application. *)
open Con_leche;;
open Source_nest_syntax;;
open Source_target_params;;
open Source_checked_return_prefix;;
open Source_opened_placeholders;;
let SOURCE_PH_APP_ERASED_PREFIX = prove
 (`!n b e name us. source_phApp b e n=SOME(name,us) ==>
   source_eraseFVarTys e=mkAppN(EConst name us)(source_openPhs n b)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_PH_APP;distinctness "option";injectivity "option";PAIR_EQ;
     SOURCE_OPEN_PHS;mkAppN;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_eraseFVarTys a0=mkAppN(EConst name us)(source_openPhs n b)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ONCE_REWRITE_TAC[SOURCE_OPEN_PHS_SNOC] THEN
  REWRITE_TAC[MKAPPN_APPEND;mkAppN;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN
  REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS] THEN ASM_REWRITE_TAC[]);;
let source_seed_prefix_shape_theorems=["SOURCE_PH_APP_ERASED_PREFIX",SOURCE_PH_APP_ERASED_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEED PREFIX SHAPE VERIFIED] %s\n%!" name)source_seed_prefix_shape_theorems;;
