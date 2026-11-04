(* Argument reduction with a separately typed result. Prop-valued arguments
   are handled through their common domain; no strictness check is added. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_claims;;
open Source_full;;
open Source_reduction;;
let SOURCE_GRADED_APP_ARGUMENT = prove
 (`!S cval env phi rho f a a'. GradedDenoted S cval env (EApp f a) phi rho /\
    GradedDenoted S cval env a' phi rho /\ interp S cval env a phi rho=interp S cval env a' phi rho ==>
    GradedDenoted S cval env (EApp f a') phi rho`,
  REWRITE_TAC[GradedDenoted] THEN MESON_TAC[]);;
let SOURCE_RED_ARGUMENT = prove
 (`!S cval env phi d f a a' A B. SetTheory S /\
    source_fullClaim S cval env phi d f (EForall A B) /\
    source_fullClaim S cval env phi d a' A /\ source_redClaim S cval env phi d a a' ==>
    source_redClaim S cval env phi d (EApp f a) (EApp f a')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d f /\ source_frame d a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d a' /\ source_leavesSub a' a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[SOURCE_FRAME_APP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `source_leavesSub a' a` THEN REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma f /\ source_ctxOkS S cval env phi d Gamma a /\
    source_leavesGr S cval env phi d f rho /\ source_leavesGr S cval env phi d a rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_APP; SOURCE_LEAVES_GR_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma a' /\ source_leavesGr S cval env phi d a' rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `f:kexpr`;`EForall A B`;`Gamma:kexpr list`;`rho:num->V`] SOURCE_FULL_AT) [] THEN
  g_use (ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `a':kexpr`;`A:kexpr`;`Gamma:kexpr list`;`rho:num->V`] SOURCE_FULL_AT) [SOURCE_GRADEDTY] THEN
  SUBGOAL_THEN `GradedDenoted S cval env (EApp (source_readAt d f) (source_readAt d a)) phi rho /\
    ~(interp S cval env (EApp (source_readAt d f) (source_readAt d a)) phi rho=st_pt S)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (EApp f a)) phi rho` THEN
    UNDISCH_TAC `~(interp S cval env (source_readAt d (EApp f a)) phi rho=st_pt S)` THEN
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(interp S cval env (source_readAt d f) phi rho=st_pt S)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GFN_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (source_readAt d f) phi rho)
    (st_piV S (interp S cval env (source_readAt d A) phi rho)
      (\x. interp S cval env (source_closeN d 1 B) phi (vpush x rho)))` ASSUME_TAC THENL
   [UNDISCH_TAC `st_mem S (interp S cval env (source_readAt d f) phi rho)
      (interp S cval env (source_readAt d (EForall A B)) phi rho)` THEN
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (source_readAt d a) phi rho)
    (interp S cval env (source_readAt d A) phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SPINE_SLOT_DOMAIN THEN MAP_EVERY EXISTS_TAC
     [`interp S cval env (source_readAt d f) phi rho`;`\x:V. interp S cval env (source_closeN d 1 B) phi (vpush x rho)`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `GradedDenoted S cval env (EApp (source_readAt d f) (source_readAt d a)) phi rho` THEN
    REWRITE_TAC[GradedDenoted] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d a) phi rho=interp S cval env (source_readAt d a') phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`;`interp S cval env (source_readAt d A) phi rho`] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
      `a:kexpr`;`a':kexpr`;`Gamma:kexpr list`;`rho:num->V`] SOURCE_RED_AT) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GradedDenoted]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
    MATCH_MP_TAC SOURCE_GRADED_APP_ARGUMENT THEN EXISTS_TAC `source_readAt d a` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[]]);;
let source_argument_theorems = [
 "SOURCE_GRADED_APP_ARGUMENT",SOURCE_GRADED_APP_ARGUMENT;
 "SOURCE_RED_ARGUMENT",SOURCE_RED_ARGUMENT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE ARGUMENT VERIFIED] %s\n%!" name) source_argument_theorems;;
