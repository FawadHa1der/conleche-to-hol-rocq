(* Fresh entries without enabled eta preserve eta construction because every
   prior former and its constructor retain the exact stored head. *)
open Con_leche;;
open Source_eta_build_family;;
open Source_nat_growth;;
open Source_resolution_lookup_growth;;
open Source_projection_types;;
open Source_reduce_retained;;
open Source_declaration_checks;;
let SOURCE_ETA_BUILD_VALUES_FRESH_NONETA = prove
 (`!S cval env ci w. source_etaBuildValues S cval env /\
   Env_find env(ci_name ci)=NONE /\ (!cv caps. ci=CIIndAll cv caps ==> ~caps_eta caps) ==>
   source_etaBuildValues S(extend_cval(ci_name ci)w cval)
    (MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lookupGrowth env(MK_env(CONS ci(env_consts env))(env_tables env))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_BASE_CONS THEN ASM_REWRITE_TAC[SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ETA_BUILD_VALUES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `ci=CIIndAll former caps` THENL
   [REWRITE_TAC[SOURCE_ETA_BUILD_FAMILY] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env tn=SOME(CIIndAll former caps)` ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find(MK_env(CONS ci(env_consts env))(env_tables env))tn=SOME(CIIndAll former caps)` THEN
    REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[ENV_FIND];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_OLD_ETA_BUILD_FAMILY THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
  MATCH_MP_TAC SOURCE_CONSTANT_OTHER_EXTENSION THEN ASM_MESON_TAC[distinctness "option"]);;
let SOURCE_CHECKED_ETA_BUILD_NONETA = prove
 (`!S cval env r cv ci w. source_etaBuildValues S cval env /\
   source_checkConstantVal r env cv=INR T /\ ci_name ci=cv_name cv /\
   (!v caps. ci=CIIndAll v caps ==> ~caps_eta caps) ==>
   source_etaBuildValues S(extend_cval(ci_name ci)w cval)
    (MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ETA_BUILD_VALUES_FRESH_NONETA THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]);;
let source_eta_build_fresh_noneta_theorems=[
 "SOURCE_ETA_BUILD_VALUES_FRESH_NONETA",SOURCE_ETA_BUILD_VALUES_FRESH_NONETA;
 "SOURCE_CHECKED_ETA_BUILD_NONETA",SOURCE_CHECKED_ETA_BUILD_NONETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ETA BUILD FRESH NONETA VERIFIED] %s\n%!" name)source_eta_build_fresh_noneta_theorems;;
