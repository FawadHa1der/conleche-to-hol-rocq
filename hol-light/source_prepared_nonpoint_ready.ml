(* A nonpoint major obtains prepared argument grading from the proven
   preparation reduction itself. This covers the path without full
   case-3 argument certificates. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_nat_reduction;;
open Source_full;;
open Source_claims;;
open Source_iota_fit;;
open Source_certified_spine;;
open Source_comparison_values;;
let SOURCE_PREPARED_NONPOINT_READY = prove
 (`!S cval env phi d Gamma rho major prepared.
   GSat S cval env Gamma phi rho /\ source_compareReady S cval env phi d Gamma rho major /\
   ~(interp S cval env(source_readAt d major)phi rho=st_pt S) /\
   source_redClaim S cval env phi d major prepared ==>
   source_compareReady S cval env phi d Gamma rho prepared /\
   ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs prepared) /\
   interp S cval env(source_readAt d prepared)phi rho=interp S cval env(source_readAt d major)phi rho /\
   ~(interp S cval env(source_readAt d prepared)phi rho=st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `major:kexpr`;`prepared:kexpr`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_RED_AT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_COMPARE_READY];STRIP_TAC] THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho prepared` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_GOOD_RED THEN EXISTS_TAC `major:kexpr` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_COMPARE_READY;SOURCE_IOTA_GOOD];ALL_TAC] THEN
  SUBGOAL_THEN `source_compareReady S cval env phi d Gamma rho prepared` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_COMPARE_READY;SOURCE_IOTA_GOOD];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC SOURCE_COMPARE_ARGS THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_MESON_TAC[];ASM_MESON_TAC[]]);;
let SOURCE_GRADED_NAMED_HEAD_ARITY = prove
 (`!S cval env phi rho d e n us ci.
   GradedDenoted S cval env(source_readAt d e)phi rho /\ getAppFn e=EConst n us /\
   Env_find env n=SOME ci ==> LENGTH us=LENGTH(cv_lparams(toConstantVal ci))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs e)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`source_readAt d(getAppFn e)`]GRADED_SPINE_INV) THEN
  REWRITE_TAC[GSYM SOURCE_READ_MKAPPN;MKAPPN_GETAPP] THEN
  ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;GradedDenoted] THEN
  MESON_TAC[injectivity "option"]);;
let source_prepared_nonpoint_ready_theorems=[
 "SOURCE_GRADED_NAMED_HEAD_ARITY",SOURCE_GRADED_NAMED_HEAD_ARITY;
 "SOURCE_PREPARED_NONPOINT_READY",SOURCE_PREPARED_NONPOINT_READY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREPARED NONPOINT READY VERIFIED] %s\n%!" name)source_prepared_nonpoint_ready_theorems;;
