(* Actual projection inference consumes field-table value laws through the
   computed dependent type, preserving every graded application slot. *)
open Con_leche;;
open Spine_model;;
open Io_grade;;
open Source_syntax;;
open Source_inference;;
open Source_nat_reduction;;
open Source_projection;;
open Source_projection_run;;
open Source_projection_frames;;
open Source_projection_reading;;
open Source_projection_types;;
let SOURCE_PROJECTION_TYPED = prove
 (`!S cval env phi d sn i e te out rho. source_projectionScoped env /\ source_projectionTypes S cval env /\
   source_inferProjection env sn i e te=INR out /\ source_frame d e /\ source_frame d te /\
   GradedDenoted S cval env(source_readAt d e)phi rho /\
   GIOMem S cval env phi(source_readAt d te)rho(interp S cval env(source_readAt d e)phi rho) ==>
   GradedDenoted S cval env(source_readAt d(EProj sn i e))phi rho /\
   GIOMem S cval env phi(source_readAt d out)rho(interp S cval env(source_readAt d(EProj sn i e))phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`env:kenv`;`sn:kname`;`i:num`;`e:kexpr`;`te:kexpr`;`out:kexpr`]SOURCE_PROJECTION_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `entry:proj_entry` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs te)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d te=mkAppN(EConst sn us)(MAP(source_readAt d)(getAppArgs te))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  UNDISCH_TAC `GIOMem S cval env phi(source_readAt d te)rho(interp S cval env(source_readAt d e)phi rho)` THEN
  ASM_REWRITE_TAC[GIOMem] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs te)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst sn us`]GRADED_SPINE_INV) THEN
  ASM_REWRITE_TAC[ALL_MAP;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO] THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_projectionBody entry us)phi
      (source_projectionBodyRho(MAP(\a. interp S cval env(source_readAt d a)phi rho)(getAppArgs te))
        (interp S cval env(source_readAt d e)phi rho)rho) /\
    st_IsTy S(interp S cval env(source_projectionBody entry us)phi
      (source_projectionBodyRho(MAP(\a. interp S cval env(source_readAt d a)phi rho)(getAppArgs te))
        (interp S cval env(source_readAt d e)phi rho)rho)) /\
    st_mem S(st_field S(SUC i)(interp S cval env(source_readAt d e)phi rho))
      (interp S cval env(source_projectionBody entry us)phi
      (source_projectionBodyRho(MAP(\a. interp S cval env(source_readAt d a)phi rho)(getAppArgs te))
        (interp S cval env(source_readAt d e)phi rho)rho))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_projectionTypes S cval env` THEN REWRITE_TAC[SOURCE_PROJECTION_TYPES] THEN
    DISCH_THEN(MP_TAC o SPECL[`sn:kname`;`i:num`;`entry:proj_entry`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL[`phi:kname->num`;`us:klevel list`;
      `MAP(\a. interp S cval env(source_readAt d a)phi rho)(getAppArgs te)`;
      `interp S cval env(source_readAt d e)phi rho`;`rho:num->V`]) THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_pe_body entry)=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROJECTION_SCOPED];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READ_PROJ;GradedDenoted;GIOMem;interp;SOURCE_PROJECTION_READING;SOURCE_PROJECTION_GRADING] THEN
  EXISTS_TAC `entry:proj_entry` THEN ASM_REWRITE_TAC[]);;
let source_projection_typed_theorems = ["SOURCE_PROJECTION_TYPED",SOURCE_PROJECTION_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION TYPED VERIFIED] %s\n%!" name)source_projection_typed_theorems;;
