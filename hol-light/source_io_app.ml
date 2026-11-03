(* Application in the source infer-only lane: the argument is not rechecked. *)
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
let SOURCE_FRAME_PI_PARTS = prove
 (`!d A B. source_frame d (EForall A B) <=>
    source_frame d A /\ source_wscoped d B /\ source_bvarBound B <= 1 /\ source_leavesBounded B`,
  REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; LEVEL_MAX_ZERO;
    SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM_APPEND; SOURCE_PRE_ZERO] THEN MESON_TAC[]);;
let SOURCE_LEAVES_GR_APP = prove
 (`!S cval env phi d f a rho. source_leavesGr S cval env phi d (EApp f a) rho <=>
    source_leavesGr S cval env phi d f rho /\ source_leavesGr S cval env phi d a rho`,
  REWRITE_TAC[SOURCE_LEAVESGR; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_IO_APP_LEAVES = prove
 (`!tf f A B a. source_leavesSub tf f /\ source_leavesSub (EForall A B) tf ==>
    source_leavesSub (source_inst1 a 0 B) (EApp f a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM_APPEND] THEN
  STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`B:kexpr`; `a:kexpr`; `0`; `l:num#kexpr`] SOURCE_INSTANTIATE_LEAVES) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE IO APP] SOURCE_IO_APPLICATION\n%!";;
let SOURCE_IO_APPLICATION = prove
 (`!S cval env phi d f a tf A B. SetTheory S /\ source_ioClaim S cval env phi d f tf /\
    source_redClaim S cval env phi d tf (EForall A B) /\
    (!X Y. tf = EForall X Y ==> EForall A B = tf) ==>
    source_ioClaim S cval env phi d (EApp f a) (source_inst1 a 0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IO_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d f /\ source_frame d a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d tf /\ source_leavesSub tf f` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d (EForall A B) /\ source_leavesSub (EForall A B) tf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d A /\ source_wscoped d B /\ source_bvarBound B <= 1 /\ source_leavesBounded B`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_IO_APP_LEAVES THEN MAP_EVERY EXISTS_TAC [`tf:kexpr`; `A:kexpr`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma f /\ source_ctxOkS S cval env phi d Gamma a`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTX_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi d f rho /\ source_leavesGr S cval env phi d a rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LEAVES_GR_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma tf /\ source_leavesGr S cval env phi d tf rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt d f) phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (EApp f a)) phi rho` THEN
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORelN S cval env phi d f tf rho (interp S cval env (source_readAt d f) phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORelN S cval env phi d f (EForall A B) rho (interp S cval env (source_readAt d f) phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLAIM_RELN_RED THEN MAP_EVERY EXISTS_TAC [`tf:kexpr`; `Gamma:kexpr list`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 a 0 B) = inst0 (source_closeN d 1 B) (source_readAt d a)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; inst0] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE]
      (ISPECL [`B:kexpr`; `a:kexpr`; `d:num`; `0`] SOURCE_CLOSE_INSTANTIATE)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; SOURCE_FRAME]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_OPEN_IORELN; SOURCE_OPEN_IOREL] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
     `source_readAt d A`; `source_closeN d 1 B`; `source_readAt d f`; `source_readAt d a`; `rho:num->V`] GIO_APP_REL) THEN
    UNDISCH_TAC `source_openIORelN S cval env phi d f (EForall A B) rho (interp S cval env (source_readAt d f) phi rho)` THEN
    UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (EApp f a)) phi rho` THEN
    REWRITE_TAC[SOURCE_OPEN_IORELN; SOURCE_OPEN_IOREL; SOURCE_READ_AT; SOURCE_CLOSEN; GSYM ONE] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_NEUTRAL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
     `source_readAt d A`; `source_closeN d 1 B`; `source_readAt d f`; `source_readAt d a`; `rho:num->V`] GIO_APP_MEMBER_OR_POINT) THEN
    UNDISCH_TAC `source_openIORelN S cval env phi d f (EForall A B) rho (interp S cval env (source_readAt d f) phi rho)` THEN
    UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (EApp f a)) phi rho` THEN
    REWRITE_TAC[SOURCE_OPEN_IORELN; SOURCE_OPEN_IOREL; SOURCE_READ_AT; SOURCE_CLOSEN; GSYM ONE] THEN ASM_MESON_TAC[]]);;
let source_io_app_theorems = [
  "SOURCE_FRAME_PI_PARTS",SOURCE_FRAME_PI_PARTS;
  "SOURCE_LEAVES_GR_APP",SOURCE_LEAVES_GR_APP;
  "SOURCE_IO_APP_LEAVES",SOURCE_IO_APP_LEAVES;
  "SOURCE_IO_APPLICATION",SOURCE_IO_APPLICATION;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE IO APP VERIFIED] %s\n%!" name) source_io_app_theorems;;
