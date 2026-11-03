(* Infer-only let substitutes its value without rechecking that value. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_frame;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Graded_kernel;;
open Io_grade;;
open Source_claims;;
open Source_io;;
let SOURCE_FRAME_LET_PARTS = prove
 (`!d A v body. source_frame d (ELet A v body) <=>
    source_frame d A /\ source_frame d v /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body`,
  REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; LEVEL_MAX_ZERO;
    SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM_APPEND; SOURCE_PRE_ZERO] THEN MESON_TAC[]);;
let SOURCE_IO_LET_LEAVES = prove
 (`!A v body. source_leavesSub (source_inst1 v 0 body) (ELet A v body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM_APPEND] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`body:kexpr`; `v:kexpr`; `0`; `l:num#kexpr`] SOURCE_INSTANTIATE_LEAVES) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE IO LET] SOURCE_IO_LET\n%!";;
let SOURCE_IO_LET = prove
 (`!S cval env phi d A v body ty. source_ioClaim S cval env phi d (source_inst1 v 0 body) ty ==>
    source_ioClaim S cval env phi d (ELet A v body) ty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_IO_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d v /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_LET_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d (source_inst1 v 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d ty /\ source_leavesSub ty (source_inst1 v 0 body)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_CLAIM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_LET_LEAVES; SOURCE_LEAVES_SUB_TRANS]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma (source_inst1 v 0 body) /\
    source_leavesGr S cval env phi d (source_inst1 v 0 body) rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_LET_LEAVES; SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 v 0 body) = inst0 (source_closeN d 1 body) (source_readAt d v)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; inst0] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE]
      (ISPECL [`body:kexpr`; `v:kexpr`; `d:num`; `0`] SOURCE_CLOSE_INSTANTIATE)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; SOURCE_FRAME]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d (ELet A v body)) phi rho =
    interp S cval env (source_readAt d (source_inst1 v 0 body)) phi rho` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INTERP_INST0; SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt d (source_inst1 v 0 body)) phi rho` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (ELet A v body)) phi rho` THEN
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GRADED_INST0; SOURCE_READ_AT]; ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORelN S cval env phi d (source_inst1 v 0 body) ty rho
    (interp S cval env (source_readAt d (source_inst1 v 0 body)) phi rho)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_OPEN_IORELN; SOURCE_NEUTRAL] THEN MESON_TAC[]]);;
let source_io_let_theorems = [
  "SOURCE_FRAME_LET_PARTS",SOURCE_FRAME_LET_PARTS;
  "SOURCE_IO_LET_LEAVES",SOURCE_IO_LET_LEAVES;
  "SOURCE_IO_LET",SOURCE_IO_LET;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE IO LET VERIFIED] %s\n%!" name) source_io_let_theorems;;
