(* The actual positive proof reader is sound through applications, binders,
   and lets. No semantic fast-reader callback is assumed. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
open Graded_kernel;;
open Source_syntax;;
open Source_frame;;
open Source_context;;
open Source_claims;;
open Source_io;;
open Source_io_app;;
open Source_reduction;;
open Source_prop_read;;
open Source_prop_inst;;
open Source_iota_fit;;
open Source_fast_head;;
open Source_certificate_sound;;
let SOURCE_READER_LAM_OPEN = prove
 (`!S cval env phi d Gamma rho A B x. source_iotaGood S cval env phi d Gamma rho (ELam A B) /\
    GSat S cval env Gamma phi rho /\ GradedDenoted S cval env (source_readAt d (ELam A B)) phi rho /\
    st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
    source_iotaGood S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (vpush x rho) (source_inst1 (EFVar d A) 0 B) /\
    GSat S cval env (CONS (source_readAt d A) Gamma) phi (vpush x rho) /\
    GradedDenoted S cval env (source_readAt (SUC d) (source_inst1 (EFVar d A) 0 B)) phi (vpush x rho) /\
    source_readAt (SUC d) (source_inst1 (EFVar d A) 0 B)=source_closeN d 1 B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD; SOURCE_FRAME_LAM; SOURCE_CTX_LAM; SOURCE_LEAVES_GR_LAM; SOURCE_GRADEDTY] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (ELam A B)) phi rho`))) THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A) 0 B)=source_closeN d 1 B` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE] (ISPECL [`B:kexpr`;`d:num`;`A:kexpr`;`0`] SOURCE_CLOSE_OPEN_BINDER)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSAT_CONS] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY]]);;
let SOURCE_READER_GOOD_RED = prove
 (`!S cval env phi d Gamma rho e out.
    source_iotaGood S cval env phi d Gamma rho e /\ GSat S cval env Gamma phi rho /\
    GradedDenoted S cval env (source_readAt d e) phi rho /\
    ~(interp S cval env (source_readAt d e) phi rho=st_pt S) /\ source_redClaim S cval env phi d e out ==>
    source_iotaGood S cval env phi d Gamma rho out /\ GradedDenoted S cval env (source_readAt d out) phi rho /\
    interp S cval env (source_readAt d e) phi rho=interp S cval env (source_readAt d out) phi rho`,
  REWRITE_TAC[SOURCE_IOTA_GOOD; SOURCE_RED_CLAIM] THEN MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]);;
let source_fast_point_head_tac : tactic =
  MATCH_MP_TAC SOURCE_FAST_HEAD_POINT THEN EXISTS_TAC `Gamma:kexpr list` THEN
  ASM_MESON_TAC[SOURCE_PROOF_PW];;
let SOURCE_FAST_POINT_BOUNDED = prove
 (`!n S cval env phi d Gamma rho e. source_proofDepth e<n /\ SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))) /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho e /\
    GradedDenoted S cval env (source_readAt d e) phi rho /\ source_proofPW env e=SOME(SOME []) ==>
    interp S cval env (source_readAt d e) phi rho=st_pt S`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN STRIP_TAC THENL
   [source_fast_point_head_tac;
    source_fast_point_head_tac;
    source_fast_point_head_tac;
    source_fast_point_head_tac;
    SUBGOAL_THEN `interp S cval env (source_readAt d a0) phi rho=st_pt S` ASSUME_TAC THENL
     [MATCH_MP_TAC ih THEN EXISTS_TAC `Gamma:kexpr list` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_PROOF_DEPTH; LT_SUC; SOURCE_PROOF_PW]) THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_IOTA_GOOD; SOURCE_FRAME_APP; SOURCE_CTX_APP; SOURCE_LEAVES_GR_APP]) THEN
      REWRITE_TAC[SOURCE_IOTA_GOOD] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (EApp a0 a1)) phi rho` THEN
      REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN MESON_TAC[];
      REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_SIMP_TAC[ST_APP_PT]];
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
    MATCH_MP_TAC ST_LAMV_TRUE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`a0:kexpr`;`a1:kexpr`;`x:V`] SOURCE_READER_LAM_OPEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_proofPW env (source_inst1 (EFVar d a0) 0 a1)=SOME(SOME []) /\
      source_proofDepth (source_inst1 (EFVar d a0) 0 a1)=source_proofDepth a1` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_PROOF_INST THEN ASM_MESON_TAC[SOURCE_PROOF_PW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`SUC d`;
      `CONS (source_readAt d a0) Gamma`;`vpush x rho`;`source_inst1 (EFVar d a0) 0 a1`] ih) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `source_proofDepth (ELam a0 a1)<SUC n` THEN REWRITE_TAC[SOURCE_PROOF_DEPTH; LT_SUC];
    source_fast_point_head_tac;
    ASM_CASES_TAC `interp S cval env (source_readAt d (ELet a0 a1 a2)) phi rho=st_pt S` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;
      `ELet a0 a1 a2`;`source_inst1 a1 0 a2`] SOURCE_READER_GOOD_RED) THEN
    ASM_REWRITE_TAC[SOURCE_RED_ZETA] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_proofPW env (source_inst1 a1 0 a2)=SOME(SOME []) /\
      source_proofDepth (source_inst1 a1 0 a2)=source_proofDepth a2` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_PROOF_INST THEN ASM_MESON_TAC[SOURCE_PROOF_PW]; ALL_TAC] THEN
    SUBGOAL_THEN `source_proofDepth a2<n` ASSUME_TAC THENL
     [UNDISCH_TAC `source_proofDepth (ELet a0 a1 a2)<SUC n` THEN REWRITE_TAC[SOURCE_PROOF_DEPTH; LT_SUC]; ALL_TAC] THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;
      `source_inst1 a1 0 a2`] ih) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    source_fast_point_head_tac;
    source_fast_point_head_tac]));;
let SOURCE_FAST_POINT = prove
 (`!S cval env phi d e. SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))) /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    source_isProofFast env e ==> source_termPoint S cval env phi d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TERM_POINT; SOURCE_IS_PROOF_FAST] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_FAST_POINT_BOUNDED THEN MAP_EVERY EXISTS_TAC [`SUC (source_proofDepth e)`;`Gamma:kexpr list`] THEN
  ASM_REWRITE_TAC[LT; SOURCE_IOTA_GOOD]);;
let source_fast_point_theorems = [
 "SOURCE_READER_LAM_OPEN",SOURCE_READER_LAM_OPEN;
 "SOURCE_READER_GOOD_RED",SOURCE_READER_GOOD_RED;
 "SOURCE_FAST_POINT_BOUNDED",SOURCE_FAST_POINT_BOUNDED;
 "SOURCE_FAST_POINT",SOURCE_FAST_POINT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE FAST POINT VERIFIED] %s\n%!" name) source_fast_point_theorems;;
