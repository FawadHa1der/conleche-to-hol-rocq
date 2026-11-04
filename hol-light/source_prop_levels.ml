(* Universe substitution through the actual bounded wrapper-backed sort reader. *)
open Con_leche;;
open Level_compare;;
open Level_zeroness;;
open Source_syntax;;
open Source_prop_read;;
open Source_prop_inst;;
open Source_prop_wrappers;;
let SOURCE_APP_HEAD_LEVELS = prove
 (`!e ps us. getAppFn (source_instantiateLevels ps us e)=source_instantiateLevels ps us (getAppFn e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS; getAppFn]);;
let SOURCE_APP_ARGS_LEVELS = prove
 (`!e ps us. getAppArgs (source_instantiateLevels ps us e)=MAP (source_instantiateLevels ps us) (getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS; getAppArgs; MAP; MAP_APPEND]);;
let SOURCE_UNWRAP_LEVELS = prove
 (`!env fuel e ps us. source_unwrapIdDefs env fuel (source_instantiateLevels ps us e)=
    source_instantiateLevels ps us (source_unwrapIdDefs env fuel e)`,
  GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[SOURCE_UNWRAP_ID_DEFS]; ALL_TAC] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_UNWRAP_ID_DEFS; SOURCE_APP_HEAD_LEVELS; SOURCE_APP_ARGS_LEVELS; LENGTH_MAP] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e` (cases "kexpr")) THEN REWRITE_TAC[SOURCE_INSTANTIATELEVELS] THEN
  REPEAT(source_reader_match_case_tac THEN REWRITE_TAC[]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_GET_D_MAP]);;
let SOURCE_PEEL_SORT_LEVELS = prove
 (`!env n e ps us u. source_peelPisW env n e=SOME (ESort u) ==>
    source_peelPisW env n (source_instantiateLevels ps us e)=SOME (ESort (uc_subst ps us u))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PEEL_PIS_W; SOURCE_UNWRAP_LEVELS; injectivity "option"] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SOURCE_INSTANTIATELEVELS]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PEEL_SUCC; SOURCE_UNWRAP_LEVELS] THEN
  STRUCT_CASES_TAC(ISPEC `source_unwrapIdDefs env 4 e` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INSTANTIATELEVELS; distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_PW_ZERO_AFTER_SUBSTITUTION = prove
 (`!phi ps us u. uc_pwHolds phi (uc_substPW ps us (uc_zeroness u)) ==> Level_eval phi (uc_subst ps us u)=0`,
  REWRITE_TAC[GSYM UC_ZERONESS_SUBST; UC_ZERONESS_HOLDS]);;
let source_prop_levels_theorems = [
 "SOURCE_APP_HEAD_LEVELS",SOURCE_APP_HEAD_LEVELS;
 "SOURCE_APP_ARGS_LEVELS",SOURCE_APP_ARGS_LEVELS;
 "SOURCE_UNWRAP_LEVELS",SOURCE_UNWRAP_LEVELS;
 "SOURCE_PEEL_SORT_LEVELS",SOURCE_PEEL_SORT_LEVELS;
 "SOURCE_PW_ZERO_AFTER_SUBSTITUTION",SOURCE_PW_ZERO_AFTER_SUBSTITUTION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROP LEVELS VERIFIED] %s\n%!" name) source_prop_levels_theorems;;
