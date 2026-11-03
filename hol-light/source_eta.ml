(* Verified source eta: neutral inference supplies actual function membership. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_frame;;
open Source_binder;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Graded_kernel;;
open Graded_eta;;
open Io_grade;;
open Source_claims;;
open Source_io;;
open Source_io_app;;
open Source_full;;
open Source_defeq;;
open Source_lambda;;
open Source_inference;;
let SOURCE_NEUTRAL_REDUCED_MEMBER = prove
 (`!S cval env phi d b tb ty Gamma rho.
    source_neutral b /\ source_ioClaim S cval env phi d b tb /\ source_redClaim S cval env phi d tb ty /\
    source_frame d b /\ source_ctxOkS S cval env phi d Gamma b /\ GSat S cval env Gamma phi rho /\
    source_leavesGr S cval env phi d b rho /\ GradedDenoted S cval env (source_readAt d b) phi rho /\
    ~(interp S cval env (source_readAt d b) phi rho = st_pt S) ==>
    source_frame d ty /\ source_ctxOkS S cval env phi d Gamma ty /\ source_leavesGr S cval env phi d ty rho /\
    GIOMem S cval env phi (source_readAt d ty) rho (interp S cval env (source_readAt d b) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d tb /\ source_leavesSub tb b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d ty /\ source_leavesSub ty tb` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma tb /\ source_leavesGr S cval env phi d tb rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `GIOMem S cval env phi (source_readAt d tb) rho (interp S cval env (source_readAt d b) phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IO_NEUTRAL_MEMBER THEN EXISTS_TAC `b:kexpr` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_IO_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB]; ASM_MESON_TAC[SOURCE_LEAVES_GR_SUB];
    MATCH_MP_TAC SOURCE_CLAIM_MEM_RED THEN MAP_EVERY EXISTS_TAC [`tb:kexpr`; `Gamma:kexpr list`] THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[SOURCE ETA] SOURCE_ETA_TYPE_VIEW\n%!";;
let SOURCE_ETA_TYPE_VIEW = prove
 (`!S cval env phi d b tb D B A Gamma rho. SetTheory S /\ source_neutral b /\
    source_ioClaim S cval env phi d b tb /\ source_redClaim S cval env phi d tb (EForall D B) /\
    source_defeqClaim S cval env phi d D A /\ source_frame d b /\ source_frame d A /\
    source_ctxOkS S cval env phi d Gamma b /\ source_ctxOkS S cval env phi d Gamma A /\ GSat S cval env Gamma phi rho /\
    source_leavesGr S cval env phi d b rho /\ source_leavesGr S cval env phi d A rho /\
    GradedDenoted S cval env (source_readAt d b) phi rho /\ source_gradedTy S cval env phi rho (source_readAt d A) /\
    ~(interp S cval env (source_readAt d b) phi rho = st_pt S) ==>
    source_frame d (EForall D B) /\ source_ctxOkS S cval env phi d Gamma B /\ source_leavesGr S cval env phi d B rho /\
    st_mem S (interp S cval env (source_readAt d b) phi rho)
      (st_piV S (interp S cval env (source_readAt d A) phi rho) (\x. interp S cval env (source_closeN d 1 B) phi (vpush x rho))) /\
    (!x. st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
      GradedDenoted S cval env (source_closeN d 1 B) phi (vpush x rho) /\ st_IsTy S (interp S cval env (source_closeN d 1 B) phi (vpush x rho))) /\
    st_lamV S (interp S cval env (source_readAt d A) phi rho) (\x. st_app S (interp S cval env (source_readAt d b) phi rho) x) =
      interp S cval env (source_readAt d b) phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GRADEDTY] THEN STRIP_TAC THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `b:kexpr`; `tb:kexpr`; `EForall D B`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_NEUTRAL_REDUCED_MEMBER) [GIOMem] THEN
  SUBGOAL_THEN `source_frame d D /\ source_ctxOkS S cval env phi d Gamma D /\ source_ctxOkS S cval env phi d Gamma B /\
    source_leavesGr S cval env phi d D rho /\ source_leavesGr S cval env phi d B rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS; SOURCE_CTX_PI; SOURCE_LEAVES_GR_PI]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (EForall D B)) phi rho`))) THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d D) phi rho = interp S cval env (source_readAt d A) phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (source_readAt d b) phi rho)
      (st_piV S (interp S cval env (source_readAt d A) phi rho) (\x. interp S cval env (source_closeN d 1 B) phi (vpush x rho)))` ASSUME_TAC THENL
   [UNDISCH_TAC `st_mem S (interp S cval env (source_readAt d b) phi rho) (interp S cval env (source_readAt d (EForall D B)) phi rho)` THEN
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ST_LAMV_ETA THEN EXISTS_TAC `\x:V. interp S cval env (source_closeN d 1 B) phi (vpush x rho)` THEN ASM_MESON_TAC[]);;
let SOURCE_ETA_APP_VIEW = prove
 (`!S cval env phi d b A fiber Gamma rho x. SetTheory S /\ source_frame d b /\ source_frame d A /\
    source_ctxOkS S cval env phi d Gamma b /\ source_ctxOkS S cval env phi d Gamma A /\
    source_leavesGr S cval env phi d b rho /\ source_leavesGr S cval env phi d A rho /\
    GradedDenoted S cval env (source_readAt d b) phi rho /\ source_gradedTy S cval env phi rho (source_readAt d A) /\
    st_mem S (interp S cval env (source_readAt d b) phi rho) (st_piV S (interp S cval env (source_readAt d A) phi rho) fiber) /\
    st_mem S x (interp S cval env (source_readAt d A) phi rho) ==>
    source_frame (SUC d) (EApp b (EFVar d A)) /\
    source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (EApp b (EFVar d A)) /\
    source_leavesGr S cval env phi (SUC d) (EApp b (EFVar d A)) (vpush x rho) /\
    GradedDenoted S cval env (source_readAt (SUC d) (EApp b (EFVar d A))) phi (vpush x rho) /\
    interp S cval env (source_readAt (SUC d) (EApp b (EFVar d A))) phi (vpush x rho) =
      st_app S (interp S cval env (source_readAt d b) phi rho) x /\
    st_mem S (interp S cval env (source_readAt (SUC d) (EApp b (EFVar d A))) phi (vpush x rho)) (fiber x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt (SUC d) (EApp b (EFVar d A)) = EApp (liftN 1 0 (source_readAt d b)) (EBVar 0)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; ADD_CLAUSES; SUC_SUB1; SUB_REFL] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_SIMP_TAC[SOURCE_READ_WEAKEN]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_FRAME_APP; SOURCE_FRAME_WEAKEN; SOURCE_FRAME_NEW];
    REWRITE_TAC[SOURCE_CTX_APP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_CTX_WEAKEN THEN ASM_MESON_TAC[SOURCE_FRAME];
      MATCH_MP_TAC SOURCE_CTX_NEW_VAR THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SOURCE_LEAVES_GR_APP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LEAVES_GR_WEAKEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[SOURCE_FRAME];
      MATCH_MP_TAC SOURCE_LEAVES_GR_NEW_VAR THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `source_readAt d b`; `x:V`; `interp S cval env (source_readAt d A) phi rho`; `fiber:V->V`] GETA_APP_TYPED) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GRADEDTY]);;
let () = Printf.printf "[SOURCE ETA] SOURCE_ETA_SOUND\n%!";;
let SOURCE_ETA_SOUND = prove
 (`!S cval env phi d A body b tb D B t. SetTheory S /\ source_neutral b /\
    source_ioClaim S cval env phi d b tb /\ source_redClaim S cval env phi d tb (EForall D B) /\
    source_defeqClaim S cval env phi d D A /\
    source_defeqClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) (EApp b (EFVar d A)) /\
    source_fullClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) t /\
    source_defeqClaim S cval env phi (SUC d) t (source_inst1 (EFVar d A) 0 B) ==>
    source_defeqClaim S cval env phi d (ELam A body) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_wscoped d body /\ source_bvarBound body <= 1 /\ source_leavesBounded body` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_LAM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma A /\ source_ctxOkS S cval env phi d Gamma body /\
    source_leavesGr S cval env phi d A rho /\ source_leavesGr S cval env phi d body rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_LAM; SOURCE_LEAVES_GR_LAM]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (ELam A body)) phi rho`))) THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `b:kexpr`; `tb:kexpr`; `D:kexpr`; `B:kexpr`; `A:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_ETA_TYPE_VIEW) [SOURCE_GRADEDTY] THEN
  SUBGOAL_THEN `source_wscoped d B /\ source_bvarBound B <= 1 /\ source_leavesBounded B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A) 0 body) = source_closeN d 1 body /\
    source_readAt (SUC d) (source_inst1 (EFVar d A) 0 B) = source_closeN d 1 B` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[SOURCE_READ_AT] THENL
     [MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`body:kexpr`; `d:num`; `A:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER));
      MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`B:kexpr`; `d:num`; `A:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER))] THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) (source_inst1 (EFVar d A) 0 body) /\ source_frame (SUC d) (source_inst1 (EFVar d A) 0 B)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (source_inst1 (EFVar d A) 0 body) /\
    source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) (source_inst1 (EFVar d A) 0 B)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) t /\ source_leavesSub t (source_inst1 (EFVar d A) 0 body)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A) Gamma) t` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `st_lamV S (interp S cval env (source_readAt d A) phi rho) (\x. st_app S (interp S cval env (source_readAt d b) phi rho) x)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `GSat S cval env (CONS (source_readAt d A) Gamma) phi (vpush x rho)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSAT_CONS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) (vpush x rho) /\
    source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 B) (vpush x rho)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) t (vpush x rho)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `SUC d`;
    `source_inst1 (EFVar d A) 0 body`; `t:kexpr`; `CONS (source_readAt d A) Gamma`; `vpush x (rho:num->V)`] SOURCE_FULL_AT) [SOURCE_GRADEDTY] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `b:kexpr`; `A:kexpr`; `\x:V. interp S cval env (source_closeN d 1 B) phi (vpush x rho)`;
    `Gamma:kexpr list`; `rho:num->V`; `x:V`] SOURCE_ETA_APP_VIEW) [SOURCE_GRADEDTY] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt (SUC d) t) phi (vpush x rho) = interp S cval env (source_closeN d 1 B) phi (vpush x rho)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `SUC d`;
      `t:kexpr`; `source_inst1 (EFVar d A) 0 B`; `CONS (source_readAt d A) Gamma`; `vpush x (rho:num->V)`] SOURCE_DEFEQ_AT) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (source_closeN d 1 body) phi (vpush x rho) =
    interp S cval env (source_readAt (SUC d) (EApp b (EFVar d A))) phi (vpush x rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `interp S cval env (source_closeN d 1 B) phi (vpush x rho)`] THEN
    REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `SUC d`;
        `source_inst1 (EFVar d A) 0 body`; `EApp b (EFVar d A)`; `CONS (source_readAt d A) Gamma`; `vpush x (rho:num->V)`] SOURCE_DEFEQ_AT) THEN
      ASM_SIMP_TAC[]]; ASM_MESON_TAC[]]);;
let SOURCE_ETA_CERT = new_definition
 `source_etaCert mode r env d A body b = if source_neutral b then
    source_bind (source_call_inferio r env d b) (\tb.
      source_bind (source_call_whnf r env d tb) (\wtb. match wtb with
        EForall D B -> source_bind (source_call_defeq r env d D A) (\ok.
          if ok then source_bind (source_call_defeq r env (SUC d) (source_inst1 (EFVar d A) 0 body) (EApp b (EFVar d A))) (\eb.
            if eb then if source_verifiedChecks mode then
              source_bind (source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 body))
                (\bt. source_call_defeq r env (SUC d) bt (source_inst1 (EFVar d A) 0 B))
            else INR T else INR F)
          else INR F)
        | _ -> INR F)) else INR F`;;
let SOURCE_ETA_CERT_SUCCESS = prove
 (`!mode r env d A body b. source_verifiedChecks mode /\ source_etaCert mode r env d A body b = INR T ==>
    source_neutral b /\ ?tb D B t. source_call_inferio r env d b = INR tb /\ source_call_whnf r env d tb = INR (EForall D B) /\
      source_call_defeq r env d D A = INR T /\
      source_call_defeq r env (SUC d) (source_inst1 (EFVar d A) 0 body) (EApp b (EFVar d A)) = INR T /\
      source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 body) = INR t /\
      source_call_defeq r env (SUC d) t (source_inst1 (EFVar d A) 0 B) = INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ETA_CERT; SOURCE_IF_FALSE_SPEC; SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[]) THEN
  MP_TAC(ISPEC `x':kexpr` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BOOL_BIND_SUCCESS; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_ETA_CERT_SOUND = prove
 (`!S cval r env phi mode d A body b. SetTheory S /\ source_verifiedChecks mode /\
    (!d e ty. source_call_inferio r env d e = INR ty ==> source_ioClaim S cval env phi d e ty) /\
    (!d e ty. source_call_infer r env d e = INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!d e e'. source_call_whnf r env d e = INR e' ==> source_redClaim S cval env phi d e e') /\
    (!d a b. source_call_defeq r env d a b = INR T ==> source_defeqClaim S cval env phi d a b) /\
    source_etaCert mode r env d A body b = INR T ==> source_defeqClaim S cval env phi d (ELam A body) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_neutral b /\ ?tb D B t. source_call_inferio r env d b = INR tb /\ source_call_whnf r env d tb = INR (EForall D B) /\
      source_call_defeq r env d D A = INR T /\
      source_call_defeq r env (SUC d) (source_inst1 (EFVar d A) 0 body) (EApp b (EFVar d A)) = INR T /\
      source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 body) = INR t /\
      source_call_defeq r env (SUC d) t (source_inst1 (EFVar d A) 0 B) = INR T` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ETA_CERT_SUCCESS THEN EXISTS_TAC `mode:source_mode` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ETA_SOUND THEN MAP_EVERY EXISTS_TAC [`tb:kexpr`; `D:kexpr`; `B:kexpr`; `t:kexpr`] THEN ASM_MESON_TAC[]);;
let SOURCE_ETA_NONNEUTRAL_DECLINES = prove
 (`!mode r env d A body b. ~(source_neutral b) ==> source_etaCert mode r env d A body b = INR F`,
  SIMP_TAC[SOURCE_ETA_CERT]);;
let source_eta_theorems = [
 "SOURCE_NEUTRAL_REDUCED_MEMBER",SOURCE_NEUTRAL_REDUCED_MEMBER;
 "SOURCE_ETA_TYPE_VIEW",SOURCE_ETA_TYPE_VIEW;
 "SOURCE_ETA_APP_VIEW",SOURCE_ETA_APP_VIEW;
 "SOURCE_ETA_SOUND",SOURCE_ETA_SOUND;
 "SOURCE_ETA_CERT_SUCCESS",SOURCE_ETA_CERT_SUCCESS;
 "SOURCE_ETA_CERT_SOUND",SOURCE_ETA_CERT_SOUND;
 "SOURCE_ETA_NONNEUTRAL_DECLINES",SOURCE_ETA_NONNEUTRAL_DECLINES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE ETA VERIFIED] %s\n%!" name) source_eta_theorems;;
