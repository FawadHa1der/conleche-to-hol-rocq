(* Grade the exact eta-fabricated syntax from constructor value slots.
   Its fields are the actual source projection terms, not supplied grades. *)
open Con_leche;;
open Spine_model;;
open Io_grade;;
open Source_syntax;;
open Source_major;;
open Source_projection_types;;
open Source_comparison_values;;
open Source_nat_reduction;;
open Source_projection;;
let SOURCE_ETA_FAB_GRADED_VALUE = prove
 (`!S cval env phi d rho tm major tn us c nf ctor cnP cnF.
   getAppFn tm=EConst tn us /\
   GradedDenoted S cval env(source_readAt d tm)phi rho /\
   GradedDenoted S cval env(source_readAt d major)phi rho /\
   Env_find env c=SOME(CICtor ctor cnP cnF) /\ LENGTH us=LENGTH(cv_lparams ctor) /\
   source_towerSlotsAll env tn nf /\
   spine_slots S(source_projectionHead S cval env phi c us)
    (APPEND(MAP(\e. interp S cval env(source_readAt d e)phi rho)(getAppArgs tm))
      (MAP(\i. st_field S(SUC i)(interp S cval env(source_readAt d major)phi rho))(source_indices nf))) /\
   spine_apps S(source_projectionHead S cval env phi c us)
    (APPEND(MAP(\e. interp S cval env(source_readAt d e)phi rho)(getAppArgs tm))
      (MAP(\i. st_field S(SUC i)(interp S cval env(source_readAt d major)phi rho))(source_indices nf)))=
    interp S cval env(source_readAt d major)phi rho ==>
   GradedDenoted S cval env(source_readAt d(mkAppN(EConst c us)(source_etaFabArgs tn(getAppArgs tm)major nf)))phi rho /\
   interp S cval env(source_readAt d(mkAppN(EConst c us)(source_etaFabArgs tn(getAppArgs tm)major nf)))phi rho=
    interp S cval env(source_readAt d major)phi rho`,
  let readconst=prove
   (`!d c us. source_readAt d(EConst c us)=EConst c us`,
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d tm=mkAppN(EConst tn us)(MAP(source_readAt d)(getAppArgs tm))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs tm)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst tn us`]GRADED_SPINE_INV) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `ALL(\e. GradedDenoted S cval env(source_readAt d e)phi rho)
    (source_etaFabArgs tn(getAppArgs tm)major nf)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_ETA_FAB_ARGS;ALL_APPEND] THEN CONJ_TAC THENL
     [ACCEPT_TAC(REWRITE_RULE[ALL_MAP;o_DEF](ASSUME
       `ALL(\e. GradedDenoted S cval env e phi rho)(MAP(source_readAt d)(getAppArgs tm))`));
      REWRITE_TAC[ALL_MAP;o_DEF;SOURCE_READ_PROJ;GradedDenoted] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `source_towerSlotsAll env tn nf` THEN
      REWRITE_TAC[SOURCE_TOWER_SLOTS_ALL;GSYM ALL_MEM] THEN MESON_TAC[cases "option"]];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_MKAPPN;readconst] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_SPINE_OF_SLOTS THEN
    ASM_REWRITE_TAC[ALL_MAP;o_DEF;SOURCE_PROJECTION_HEAD_RHO;GSYM MAP_o] THEN CONJ_TAC THENL
     [REWRITE_TAC[GradedDenoted] THEN EXISTS_TAC `CICtor ctor cnP cnF` THEN ASM_REWRITE_TAC[toConstantVal];
      ASM_REWRITE_TAC[SOURCE_ETA_FAB_ARGS;MAP_APPEND;SOURCE_PROJECTION_VALUES]];
    ASM_REWRITE_TAC[SPINE_INTERP_APPS;SOURCE_PROJECTION_HEAD_RHO;GSYM MAP_o;o_DEF;
      SOURCE_ETA_FAB_ARGS;MAP_APPEND;SOURCE_PROJECTION_VALUES]]);;
let source_eta_fabrication_value_theorems=[
 "SOURCE_ETA_FAB_GRADED_VALUE",SOURCE_ETA_FAB_GRADED_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ETA FABRICATION VALUE VERIFIED] %s\n%!" name)source_eta_fabrication_value_theorems;;
