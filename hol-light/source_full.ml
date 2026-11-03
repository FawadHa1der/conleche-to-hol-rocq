(* Full inference establishes grading, typehood and ordinary membership. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_frame;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Graded_kernel;;
open Source_claims;;
open Source_io;;
open Source_io_app;;
open Source_io_let;;
open Source_inference;;
let SOURCE_FULL_AT = prove
 (`!S cval env phi d e ty Gamma rho. source_fullClaim S cval env phi d e ty /\ source_frame d e /\
    source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d e rho ==>
    GradedDenoted S cval env (source_readAt d e) phi rho /\ source_gradedTy S cval env phi rho (source_readAt d ty) /\
    st_mem S (interp S cval env (source_readAt d e) phi rho) (interp S cval env (source_readAt d ty) phi rho)`,
  REWRITE_TAC[SOURCE_FULL_CLAIM] THEN MESON_TAC[]);;
let SOURCE_RED_AT = prove
 (`!S cval env phi d e e' Gamma rho. source_redClaim S cval env phi d e e' /\ source_frame d e /\
    source_ctxOkS S cval env phi d Gamma e /\ GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d e rho /\
    GradedDenoted S cval env (source_readAt d e) phi rho /\ ~(interp S cval env (source_readAt d e) phi rho = st_pt S) ==>
    GradedDenoted S cval env (source_readAt d e') phi rho /\
    interp S cval env (source_readAt d e) phi rho = interp S cval env (source_readAt d e') phi rho`,
  REWRITE_TAC[SOURCE_RED_CLAIM] THEN MESON_TAC[]);;
let SOURCE_FULL_TYPE_IN_SORT = prove
 (`!S cval env phi d e s u Gamma rho. SetTheory S /\ source_fullClaim S cval env phi d e s /\
    source_redClaim S cval env phi d s (ESort u) /\ source_frame d e /\ source_ctxOkS S cval env phi d Gamma e /\
    GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d e rho ==>
    GradedDenoted S cval env (source_readAt d e) phi rho /\
    st_mem S (interp S cval env (source_readAt d e) phi rho) (st_typeU S (Level_eval phi u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d s /\ source_leavesSub s e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_CLAIM]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `e:kexpr`; `s:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_AT) [SOURCE_GRADEDTY] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma s /\ source_leavesGr S cval env phi d s rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d (ESort u) = ESort u` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `s:kexpr`; `ESort u`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_RED_AT) [ST_ISTY_NE_PT; interp] THEN
  ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE FULL] SOURCE_FULL_LET\n%!";;
let SOURCE_FULL_LET = prove
 (`!S cval env phi d A v body tv ty. source_fullClaim S cval env phi d v tv /\
    source_fullClaim S cval env phi d (source_inst1 v 0 body) ty ==>
    source_fullClaim S cval env phi d (ELet A v body) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FULL_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d v /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_LET_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d (source_inst1 v 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d ty /\ source_leavesSub ty (source_inst1 v 0 body)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_CLAIM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_LET_LEAVES; SOURCE_LEAVES_SUB_TRANS]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_leavesSub v (ELet A v body)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma v /\ source_leavesGr S cval env phi d v rho /\
    source_ctxOkS S cval env phi d Gamma (source_inst1 v 0 body) /\
    source_leavesGr S cval env phi d (source_inst1 v 0 body) rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_LET_LEAVES; SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `v:kexpr`; `tv:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_AT) [] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `source_inst1 v 0 body`; `ty:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_AT) [] THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 v 0 body) = inst0 (source_closeN d 1 body) (source_readAt d v)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; inst0] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE]
      (ISPECL [`body:kexpr`; `v:kexpr`; `d:num`; `0`] SOURCE_CLOSE_INSTANTIATE)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; SOURCE_FRAME]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d (ELet A v body)) phi rho =
    interp S cval env (source_readAt d (source_inst1 v 0 body)) phi rho` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INTERP_INST0; SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (source_inst1 v 0 body)) phi rho` THEN
  ASM_SIMP_TAC[GRADED_INST0] THEN REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE] THEN
  ASM_REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE FULL] SOURCE_FULL_APPLICATION\n%!";;
let SOURCE_FULL_APPLICATION = prove
 (`!S cval env phi d f a tf A B ta. SetTheory S /\ source_fullClaim S cval env phi d f tf /\
    source_redClaim S cval env phi d tf (EForall A B) /\ source_fullClaim S cval env phi d a ta /\
    source_defeqClaim S cval env phi d ta A ==>
    source_fullClaim S cval env phi d (EApp f a) (source_inst1 a 0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FULL_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d f /\ source_frame d a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d tf /\ source_leavesSub tf f /\ source_frame d ta /\ source_leavesSub ta a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d (EForall A B) /\ source_leavesSub (EForall A B) tf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d A /\ source_wscoped d B /\ source_bvarBound B <= 1 /\ source_leavesBounded B`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_IO_APP_LEAVES THEN MAP_EVERY EXISTS_TAC [`tf:kexpr`; `A:kexpr`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma f /\ source_ctxOkS S cval env phi d Gamma a /\
    source_leavesGr S cval env phi d f rho /\ source_leavesGr S cval env phi d a rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTX_APP; SOURCE_LEAVES_GR_APP]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma tf /\ source_leavesGr S cval env phi d tf rho /\
    source_ctxOkS S cval env phi d Gamma ta /\ source_leavesGr S cval env phi d ta rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesSub A tf` ASSUME_TAC THENL
   [UNDISCH_TAC `source_leavesSub (EForall A B) tf` THEN REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma A /\ source_leavesGr S cval env phi d A rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `f:kexpr`; `tf:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_AT) [SOURCE_GRADEDTY] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `tf:kexpr`; `EForall A B`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_RED_AT) [ST_ISTY_NE_PT] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `a:kexpr`; `ta:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_AT) [SOURCE_GRADEDTY] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (EForall A B)) phi rho`))) THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d ta) phi rho = interp S cval env (source_readAt d A) phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `source_defeqClaim S cval env phi d ta A` THEN REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN
    ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (source_readAt d a) phi rho) (interp S cval env (source_readAt d A) phi rho)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (source_readAt d f) phi rho)
    (st_piV S (interp S cval env (source_readAt d A) phi rho) (\x. interp S cval env (source_closeN d 1 B) phi (vpush x rho)))` ASSUME_TAC THENL
   [UNDISCH_TAC `st_mem S (interp S cval env (source_readAt d f) phi rho) (interp S cval env (source_readAt d tf) phi rho)` THEN
    ASM_REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 a 0 B) = inst0 (source_closeN d 1 B) (source_readAt d a)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; inst0] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE]
      (ISPECL [`B:kexpr`; `a:kexpr`; `d:num`; `0`] SOURCE_CLOSE_INSTANTIATE)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; SOURCE_FRAME]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN MATCH_MP_TAC GRADED_APP_TYPED THEN
    MAP_EVERY EXISTS_TAC [`interp S cval env (source_readAt d A) phi rho`; `\x:V. interp S cval env (source_closeN d 1 B) phi (vpush x rho)`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_GRADEDTY; GRADED_INST0; INTERP_INST0] THEN REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `interp S cval env (source_readAt d A) phi rho`; `\x:V. interp S cval env (source_closeN d 1 B) phi (vpush x rho)`;
    `interp S cval env (source_readAt d f) phi rho`; `interp S cval env (source_readAt d a) phi rho`] ST_APP_MEM_PIV_ALL)) THEN ASM_REWRITE_TAC[]);;
let SOURCE_FULL_OPEN_AT = prove
 (`!S cval env phi d A body ty Gamma rho. source_fullClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) ty /\
    source_frame d A /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body /\
    source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma body /\ GSat S cval env Gamma phi rho /\
    source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d body rho /\
    source_gradedTy S cval env phi rho (source_readAt d A) ==>
    !x. st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
      GradedDenoted S cval env (source_closeN d 1 body) phi (vpush x rho) /\
      source_gradedTy S cval env phi (vpush x rho) (source_readAt (SUC d) ty) /\
      st_mem S (interp S cval env (source_closeN d 1 body) phi (vpush x rho))
        (interp S cval env (source_readAt (SUC d) ty) phi (vpush x rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame (SUC d) (source_inst1 (EFVar d A) 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (source_inst1 (EFVar d A) 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `GSat S cval env (CONS (source_readAt d A) Gamma) phi (vpush x rho)` ASSUME_TAC THENL
   [REWRITE_TAC[GSAT_CONS] THEN ASM_MESON_TAC[SOURCE_GRADEDTY]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) (vpush x rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A) 0 body) = source_closeN d 1 body` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`body:kexpr`; `d:num`; `A:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; ONE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `SUC d`;
    `source_inst1 (EFVar d A) 0 body`; `ty:kexpr`; `CONS (source_readAt d A) Gamma`; `vpush x (rho:num->V)`] SOURCE_FULL_AT) THEN
  ASM_REWRITE_TAC[]);;
let () = Printf.printf "[SOURCE FULL] SOURCE_FULL_LAMBDA\n%!";;
let SOURCE_FULL_LAMBDA = prove
 (`!S cval env phi d A body s u ty. SetTheory S /\ source_fullClaim S cval env phi d A s /\
    source_redClaim S cval env phi d s (ESort u) /\
    source_fullClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) ty ==>
    source_fullClaim S cval env phi d (ELam A body) (EForall A (source_abstract1 d 0 ty))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FULL_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_LAM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) (source_inst1 (EFVar d A) 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) ty /\ source_leavesSub ty (source_inst1 (EFVar d A) 0 body)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_CLAIM]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_INFERRED_PI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_INFERRED_PI_LEAVES THEN ASM_MESON_TAC[SOURCE_FRAME]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma body /\
    source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d body rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTX_LAM; SOURCE_LEAVES_GR_LAM]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `A:kexpr`; `s:kexpr`; `u:klevel`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_TYPE_IN_SORT) [] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho (source_readAt d A)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_GRADEDTY] THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `A:kexpr`; `body:kexpr`; `ty:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_OPEN_AT) [] THEN
  SUBGOAL_THEN `source_readAt d (EForall A (source_abstract1 d 0 ty)) = EForall (source_readAt d A) (source_readAt (SUC d) ty)` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GSYM ONE] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`ty:kexpr`; `d:num`; `0`] SOURCE_CLOSE_ABSTRACT)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; SOURCE_FRAME]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_GRADEDTY]; ASM_MESON_TAC[];
      EXISTS_TAC `\x:V. interp S cval env (source_readAt (SUC d) ty) phi (vpush x rho)` THEN ASM_MESON_TAC[SOURCE_GRADEDTY]];
    REWRITE_TAC[SOURCE_GRADEDTY; GradedDenoted; interp] THEN
    ASM_SIMP_TAC[ST_ISTY_PIV] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_GRADEDTY]; ASM_MESON_TAC[SOURCE_GRADEDTY]; ASM_MESON_TAC[SOURCE_GRADEDTY];
      REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
      MATCH_MP_TAC ST_LAMV_MEM THEN ASM_MESON_TAC[SOURCE_GRADEDTY]]]);;
let SOURCE_FULL_APPLICATION_BODY = prove
 (`!S cval r env phi d f a tf A B ta. SetTheory S /\
    source_call_infer r env d f = INR tf /\ source_call_whnf r env d tf = INR (EForall A B) /\
    source_call_infer r env d a = INR ta /\ source_defeqArg r env d a ta A = INR T /\
    source_fullClaim S cval env phi d f tf /\ source_redClaim S cval env phi d tf (EForall A B) /\
    source_fullClaim S cval env phi d a ta /\ source_defeqClaim S cval env phi d ta A ==>
    source_inferFullBody r env d (EApp f a) = INR (source_inst1 a 0 B) /\
    source_fullClaim S cval env phi d (EApp f a) (source_inst1 a 0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BODY_FULL_APPLICATION THEN MAP_EVERY EXISTS_TAC [`tf:kexpr`; `A:kexpr`; `ta:kexpr`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_FULL_APPLICATION THEN MAP_EVERY EXISTS_TAC [`tf:kexpr`; `A:kexpr`; `ta:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_FULL_LET_BODY = prove
 (`!S cval r env phi d A v body s u tv ty.
    source_call_infer r env d A = INR s /\ source_ensureSort r env d s = INR u /\
    source_call_infer r env d v = INR tv /\ source_call_defeq r env d tv A = INR T /\
    source_call_infer r env d (source_inst1 v 0 body) = INR ty /\
    source_fullClaim S cval env phi d v tv /\ source_fullClaim S cval env phi d (source_inst1 v 0 body) ty ==>
    source_inferFullBody r env d (ELet A v body) = INR ty /\ source_fullClaim S cval env phi d (ELet A v body) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_BIND_INR; SOURCE_GUARD] THEN
  MATCH_MP_TAC SOURCE_FULL_LET THEN EXISTS_TAC `tv:kexpr` THEN ASM_REWRITE_TAC[]);;
let SOURCE_FULL_LAMBDA_BODY = prove
 (`!S cval r env phi d A body s u ty. SetTheory S /\
    source_call_infer r env d A = INR s /\ source_ensureSort r env d s = INR u /\
    source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 body) = INR ty /\
    source_fullClaim S cval env phi d A s /\ source_redClaim S cval env phi d s (ESort u) /\
    source_fullClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) ty ==>
    source_inferFullBody r env d (ELam A body) = INR (EForall A (source_abstract1 d 0 ty)) /\
    source_fullClaim S cval env phi d (ELam A body) (EForall A (source_abstract1 d 0 ty))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_BIND_INR] THEN
  MATCH_MP_TAC SOURCE_FULL_LAMBDA THEN MAP_EVERY EXISTS_TAC [`s:kexpr`; `u:klevel`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_FULL_OPEN_SORT_AT = prove
 (`!S cval env phi d A body ty u Gamma rho. SetTheory S /\
    source_fullClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) ty /\ source_redClaim S cval env phi (SUC d) ty (ESort u) /\
    source_frame d A /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body /\
    source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma body /\ GSat S cval env Gamma phi rho /\
    source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d body rho /\
    source_gradedTy S cval env phi rho (source_readAt d A) ==>
    !x. st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
      GradedDenoted S cval env (source_closeN d 1 body) phi (vpush x rho) /\
      st_mem S (interp S cval env (source_closeN d 1 body) phi (vpush x rho)) (st_typeU S (Level_eval phi u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame (SUC d) (source_inst1 (EFVar d A) 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (source_inst1 (EFVar d A) 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `GSat S cval env (CONS (source_readAt d A) Gamma) phi (vpush x rho)` ASSUME_TAC THENL
   [REWRITE_TAC[GSAT_CONS] THEN ASM_MESON_TAC[SOURCE_GRADEDTY]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) (vpush x rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A) 0 body) = source_closeN d 1 body` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`body:kexpr`; `d:num`; `A:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; ONE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `SUC d`;
    `source_inst1 (EFVar d A) 0 body`; `ty:kexpr`; `u:klevel`; `CONS (source_readAt d A) Gamma`; `vpush x (rho:num->V)`] SOURCE_FULL_TYPE_IN_SORT) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_LEAVES_GR_PI = prove
 (`!S cval env phi d A B rho. source_leavesGr S cval env phi d (EForall A B) rho <=>
    source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d B rho`,
  REWRITE_TAC[SOURCE_LEAVESGR; SOURCE_FVARLEAVES; MEM_APPEND] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE FULL] SOURCE_FULL_PI\n%!";;
let SOURCE_FULL_PI = prove
 (`!S cval env phi d A body s t u v. SetTheory S /\ source_fullClaim S cval env phi d A s /\
    source_redClaim S cval env phi d s (ESort u) /\
    source_fullClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) t /\
    source_redClaim S cval env phi (SUC d) t (ESort v) ==>
    source_fullClaim S cval env phi d (EForall A body) (ESort (LIMax u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FULL_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES; MEM]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma body /\
    source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d body rho`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CTX_PI; SOURCE_LEAVES_GR_PI]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `A:kexpr`; `s:kexpr`; `u:klevel`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_TYPE_IN_SORT) [] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho (source_readAt d A)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_GRADEDTY] THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `A:kexpr`; `body:kexpr`; `t:kexpr`; `v:klevel`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_OPEN_SORT_AT) [] THEN
  SUBGOAL_THEN `!x. st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
    st_IsTy S (interp S cval env (source_closeN d 1 body) phi (vpush x rho))` ASSUME_TAC THENL
   [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
  ASM_SIMP_TAC[SOURCE_GRADEDTY; GradedDenoted; interp; LEVEL_EVAL; ST_ISTY_TYPEU] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_GRADEDTY]; MATCH_MP_TAC ST_PIV_MEM_TYPEU THEN ASM_SIMP_TAC[]]);;
let SOURCE_FULL_PI_BODY = prove
 (`!S cval full r env phi d A body s t u v. SetTheory S /\
    source_call_infer r env d A = INR s /\ source_ensureSort r env d s = INR u /\
    source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 body) = INR t /\ source_ensureSort r env (SUC d) t = INR v /\
    source_fullClaim S cval env phi d A s /\ source_redClaim S cval env phi d s (ESort u) /\
    source_fullClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) t /\ source_redClaim S cval env phi (SUC d) t (ESort v) ==>
    source_inferBody full r env d (EForall A body) = INR (ESort (LIMax u v)) /\
    source_fullClaim S cval env phi d (EForall A body) (ESort (LIMax u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_BODY; SOURCE_BIND_INR] THEN
  MATCH_MP_TAC SOURCE_FULL_PI THEN MAP_EVERY EXISTS_TAC [`s:kexpr`; `t:kexpr`] THEN ASM_REWRITE_TAC[]);;

let source_full_theorems = [
  "SOURCE_FULL_AT",SOURCE_FULL_AT;
  "SOURCE_RED_AT",SOURCE_RED_AT;
  "SOURCE_FULL_TYPE_IN_SORT",SOURCE_FULL_TYPE_IN_SORT;
  "SOURCE_FULL_LET",SOURCE_FULL_LET;
  "SOURCE_FULL_APPLICATION",SOURCE_FULL_APPLICATION;
  "SOURCE_FULL_OPEN_AT",SOURCE_FULL_OPEN_AT;
  "SOURCE_FULL_LAMBDA",SOURCE_FULL_LAMBDA;
  "SOURCE_FULL_APPLICATION_BODY",SOURCE_FULL_APPLICATION_BODY;
  "SOURCE_FULL_LET_BODY",SOURCE_FULL_LET_BODY;
  "SOURCE_FULL_LAMBDA_BODY",SOURCE_FULL_LAMBDA_BODY;
  "SOURCE_FULL_OPEN_SORT_AT",SOURCE_FULL_OPEN_SORT_AT;
  "SOURCE_LEAVES_GR_PI",SOURCE_LEAVES_GR_PI;
  "SOURCE_FULL_PI",SOURCE_FULL_PI;
  "SOURCE_FULL_PI_BODY",SOURCE_FULL_PI_BODY;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE FULL VERIFIED] %s\n%!" name) source_full_theorems;;
