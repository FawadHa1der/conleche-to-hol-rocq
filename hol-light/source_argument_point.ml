(* Argument congruence when a graded enclosing computation forces the
   original argument off the proof point. *)
open Con_leche;;
open Spine_model;;
open Source_claims;;
open Source_reduction;;
open Source_argument;;
let SOURCE_RED_ARGUMENT_NONPOINT = prove
 (`!S cval env phi d f a b. source_redClaim S cval env phi d a b /\
   (!Gamma rho. source_ctxOkS S cval env phi d Gamma(EApp f a) /\ GSat S cval env Gamma phi rho /\
     source_leavesGr S cval env phi d(EApp f a)rho /\
     GradedDenoted S cval env(source_readAt d(EApp f a))phi rho /\
     ~(interp S cval env(source_readAt d(EApp f a))phi rho=st_pt S) ==>
     ~(interp S cval env(source_readAt d a)phi rho=st_pt S)) ==>
   source_redClaim S cval env phi d(EApp f a)(EApp f b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d f /\ source_frame d a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_APP];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d b /\ source_leavesSub b a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[SOURCE_FRAME_APP];ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `source_leavesSub b a` THEN REWRITE_TAC[SOURCE_LEAVES_SUB;SOURCE_FVARLEAVES;MEM_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma a /\ source_leavesGr S cval env phi d a rho /\
    ~(interp S cval env(source_readAt d a)phi rho=st_pt S)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_APP;SOURCE_LEAVES_GR_APP];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(EApp(source_readAt d f)(source_readAt d a))phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(EApp f a))phi rho` THEN
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `a:kexpr`;`b:kexpr`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_RED_AT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[GradedDenoted];STRIP_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
    MATCH_MP_TAC SOURCE_GRADED_APP_ARGUMENT THEN EXISTS_TAC `source_readAt d a` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[]]);;
let ()=if hyp SOURCE_RED_ARGUMENT_NONPOINT<>[] then failwith "Open argument hypotheses" else
 Printf.printf "[SOURCE ARGUMENT POINT VERIFIED] SOURCE_RED_ARGUMENT_NONPOINT\n%!";;
