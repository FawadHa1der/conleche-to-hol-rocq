(* Compared arguments retain conditional equality at the proof point, with
   their actual frames, contexts and graded readings carried explicitly. *)
open Con_leche;;
open Spine_model;;
open Plain_rule;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_defeq;;
open Source_quick;;
open Source_major;;
open Source_nat_reduction;;
open Source_identity_unwrap;;
open Source_projection;;
let SOURCE_WEAK_EQ = new_definition
 `source_weakEq S x y <=> ~(x=st_pt S) /\ ~(y=st_pt S) ==> x=y`;;
let SOURCE_COMPARE_READY = new_definition
 `source_compareReady S cval env phi d Gamma rho e <=> source_frame d e /\
   source_ctxOkS S cval env phi d Gamma e /\ source_leavesGr S cval env phi d e rho /\
   GradedDenoted S cval env(source_readAt d e)phi rho`;;
let SOURCE_COMPARE_ARGS = prove
 (`!S cval env phi d Gamma rho e. source_compareReady S cval env phi d Gamma rho e ==>
   ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_COMPARE_READY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)(getAppArgs e)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs e)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`rho:num->V`;`source_readAt d(getAppFn e)`]GRADED_SPINE_INV) THEN
    REWRITE_TAC[GSYM SOURCE_READ_MKAPPN;MKAPPN_GETAPP;ALL_MAP;o_DEF] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM;SOURCE_COMPARE_READY] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_leavesSub a e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_ARG_SUB;MKAPPN_GETAPP];ALL_TAC] THEN
  ASM_MESON_TAC[ALL_MEM;SOURCE_CTX_SUB;SOURCE_LEAVES_GR_SUB]);;
let SOURCE_COMPARE_TAKE_DROP = prove
 (`!S cval env phi d Gamma rho xs n. ALL(source_compareReady S cval env phi d Gamma rho)xs ==>
   ALL(source_compareReady S cval env phi d Gamma rho)(rule_take n xs) /\
   ALL(source_compareReady S cval env phi d Gamma rho)(rule_drop n xs)`,
  MESON_TAC[RULE_ALL_TAKE_DROP]);;
let SOURCE_COMPARE_PROJECTIONS = prove
 (`!S cval env phi d Gamma rho sn e n. source_compareReady S cval env phi d Gamma rho e /\
   source_towerSlotsAll env sn n ==>
   ALL(source_compareReady S cval env phi d Gamma rho)(MAP(\i. EProj sn i e)(source_indices n))`,
  REWRITE_TAC[SOURCE_COMPARE_READY;SOURCE_TOWER_SLOTS_ALL;ALL_MAP] THEN
  REWRITE_TAC[GSYM ALL_MEM;o_DEF;SOURCE_COMPARE_READY;SOURCE_FRAME_PROJ;SOURCE_CTX_PROJ;SOURCE_LEAVES_GR_PROJ;SOURCE_READ_PROJ;GradedDenoted] THEN
  MESON_TAC[cases "option"]);;
let SOURCE_COMPARE_VALUES = prove
 (`!xs ys S cval env phi d Gamma rho. GSat S cval env Gamma phi rho /\
   ALL2(source_defeqClaim S cval env phi d)xs ys /\
   ALL(source_compareReady S cval env phi d Gamma rho)xs /\ ALL(source_compareReady S cval env phi d Gamma rho)ys ==>
   ALL2(source_weakEq S)(MAP(\e. interp S cval env(source_readAt d e)phi rho)xs)
    (MAP(\e. interp S cval env(source_readAt d e)phi rho)ys)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN REWRITE_TAC[ALL2;ALL;MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
  REWRITE_TAC[ALL2;ALL;MAP] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_WEAK_EQ] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEFEQ_AT THEN
    EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_COMPARE_READY];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_PROJECTION_VALUES = prove
 (`!S cval env phi d rho sn e n.
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(MAP(\i. EProj sn i e)(source_indices n))=
   MAP(\i. st_field S(SUC i)(interp S cval env(source_readAt d e)phi rho))(source_indices n)`,
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_READ_PROJ;interp]);;
let source_comparison_values_theorems = [
 "SOURCE_COMPARE_ARGS",SOURCE_COMPARE_ARGS;
 "SOURCE_COMPARE_TAKE_DROP",SOURCE_COMPARE_TAKE_DROP;
 "SOURCE_COMPARE_PROJECTIONS",SOURCE_COMPARE_PROJECTIONS;
 "SOURCE_COMPARE_VALUES",SOURCE_COMPARE_VALUES;
 "SOURCE_PROJECTION_VALUES",SOURCE_PROJECTION_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE COMPARISON VALUES VERIFIED] %s\n%!" name)source_comparison_values_theorems;;
