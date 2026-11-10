(* Argument congruence supplied by actual certificate-derived grading and
   value agreement, including proof-point arguments. *)
open Con_leche;;
open Spine_model;;
open Source_claims;;
open Source_reduction;;
open Source_argument;;
let SOURCE_RED_ARGUMENT_CERTIFIED = prove
 (`!S cval env phi d f a b. source_redClaim S cval env phi d a b /\
   (!Gamma rho. source_frame d(EApp f a) /\ source_ctxOkS S cval env phi d Gamma(EApp f a) /\ GSat S cval env Gamma phi rho /\
     source_leavesGr S cval env phi d(EApp f a)rho /\
     GradedDenoted S cval env(source_readAt d(EApp f a))phi rho /\
     ~(interp S cval env(source_readAt d(EApp f a))phi rho=st_pt S) ==>
     GradedDenoted S cval env(source_readAt d b)phi rho /\
     interp S cval env(source_readAt d a)phi rho=interp S cval env(source_readAt d b)phi rho) ==>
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
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d b)phi rho /\
    interp S cval env(source_readAt d a)phi rho=interp S cval env(source_readAt d b)phi rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(EApp(source_readAt d f)(source_readAt d a))phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(EApp f a))phi rho` THEN
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
    MATCH_MP_TAC SOURCE_GRADED_APP_ARGUMENT THEN EXISTS_TAC `source_readAt d a` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[]]);;
let ()=if hyp SOURCE_RED_ARGUMENT_CERTIFIED<>[] then failwith "Open argument hypotheses" else
 Printf.printf "[SOURCE ARGUMENT CERTIFIED VERIFIED] SOURCE_RED_ARGUMENT_CERTIFIED\n%!";;
