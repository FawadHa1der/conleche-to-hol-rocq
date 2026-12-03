(* The construction invariant grades the exact eta syntax using the
   source's projection-table guard and the typed former application. *)
open Con_leche;;
open Spine_model;;
open Io_grade;;
open Source_syntax;;
open Source_nat_reduction;;
open Source_projection_types;;
open Source_eta_fabrication_value;;
open Source_eta_build_family;;
let SOURCE_ETA_BUILD_FAB_GRADED_VALUE = prove
 (`!S cval env phi d rho tm major tn us former caps.
   source_etaBuildFamily S cval env tn former caps /\ caps_eta caps /\
   getAppFn tm=EConst tn us /\ LENGTH(getAppArgs tm)=caps_etaParams caps /\
   LENGTH us=LENGTH(cv_lparams former) /\ source_towerSlotsAll env tn(caps_etaFields caps) /\
   GradedDenoted S cval env(source_readAt d major)phi rho /\
   GIOMem S cval env phi(source_readAt d tm)rho(interp S cval env(source_readAt d major)phi rho) /\
   ~(interp S cval env(source_readAt d major)phi rho=st_pt S) ==>
   GradedDenoted S cval env(source_readAt d(mkAppN(EConst(caps_etaCtor caps)us)
    (source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps))))phi rho /\
   interp S cval env(source_readAt d(mkAppN(EConst(caps_etaCtor caps)us)
    (source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps))))phi rho=
   interp S cval env(source_readAt d major)phi rho`,
  let params=`MAP(\e. interp S cval env(source_readAt d e)phi rho)(getAppArgs tm)` in
  let value=`interp S cval env(source_readAt d major)phi rho` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP(REWRITE_RULE[SOURCE_ETA_BUILD_FAMILY]
    (ASSUME `source_etaBuildFamily S cval env tn former caps`))(ASSUME `caps_eta caps`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `cnP:num`(X_CHOOSE_THEN `cnF:num` STRIP_ASSUME_TAC)))ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(cv_lparams ctor)` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d tm=mkAppN(EConst tn us)(MAP(source_readAt d)(getAppArgs tm))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d tm)phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[GIOMem];ALL_TAC] THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs tm)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst tn us`]GRADED_SPINE_INV) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[
    ASSUME `source_readAt d tm=mkAppN(EConst tn us)(MAP(source_readAt d)(getAppArgs tm))`;
    GIOMem;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO]
    (ASSUME `GIOMem S cval env phi(source_readAt d tm)rho
      (interp S cval env(source_readAt d major)phi rho)`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`phi:kname->num`;`us:klevel list`;params;value]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_MAP];STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `d:num`;`rho:num->V`;`tm:kexpr`;`major:kexpr`;`tn:kname`;`us:klevel list`;
    `caps_etaCtor caps`;`caps_etaFields caps`;`ctor:constant_val`;`cnP:num`;`cnF:num`]SOURCE_ETA_FAB_GRADED_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_eta_build_fabrication_theorems=[
 "SOURCE_ETA_BUILD_FAB_GRADED_VALUE",SOURCE_ETA_BUILD_FAB_GRADED_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ETA BUILD FABRICATION VERIFIED] %s\n%!" name)source_eta_build_fabrication_theorems;;
