(* Actual full constructor certificates yield membership in every residual
   domain. Raw arity then connects these residuals to the stored telescope. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
open Source_syntax;;
open Source_frame;;
open Source_context;;
open Source_claims;;
open Source_io_app;;
open Source_full;;
open Source_inference;;
open Source_iota;;
open Source_iota_certificates;;
open Source_telescope;;
let SOURCE_IOTA_GOOD = new_definition
 `source_iotaGood S cval env phi d Gamma rho e <=> source_frame d e /\
    source_ctxOkS S cval env phi d Gamma e /\ source_leavesGr S cval env phi d e rho`;;
let SOURCE_IOTA_GOOD_DOMAIN = prove
 (`!S cval env phi d Gamma rho A B. source_iotaGood S cval env phi d Gamma rho (EForall A B) ==>
    source_iotaGood S cval env phi d Gamma rho A`,
  REWRITE_TAC[SOURCE_IOTA_GOOD; SOURCE_FRAME_PI_PARTS; SOURCE_CTX_PI; SOURCE_LEAVES_GR_PI] THEN MESON_TAC[]);;
let SOURCE_IOTA_GOOD_RESIDUAL = prove
 (`!S cval env phi d Gamma rho A B a. source_iotaGood S cval env phi d Gamma rho (EForall A B) /\
    source_iotaGood S cval env phi d Gamma rho a ==> source_iotaGood S cval env phi d Gamma rho (source_inst1 a 0 B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD; SOURCE_FRAME_PI_PARTS; SOURCE_CTX_PI; SOURCE_LEAVES_GR_PI] THEN STRIP_TAC THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CTX_INSTANTIATE; SOURCE_LEAVES_GR_INSTANTIATE]);;
let SOURCE_IOTA_RESIDUAL_READ = prove
 (`!d A B a. source_frame d (EForall A B) /\ source_frame d a ==>
    source_readAt d (source_inst1 a 0 B) = inst0 (source_closeN d 1 B) (source_readAt d a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_PI_PARTS] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_READ_AT; inst0] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE]
    (ISPECL [`B:kexpr`; `a:kexpr`; `d:num`; `0`] SOURCE_CLOSE_INSTANTIATE)) THEN
  ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; SOURCE_FRAME]);;
let SOURCE_IOTA_DOMAIN_GRADED = prove
 (`!S cval env phi rho d A B. GradedDenoted S cval env (source_readAt d (EForall A B)) phi rho ==>
    source_gradedTy S cval env phi rho (source_readAt d A)`,
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; SOURCE_GRADEDTY] THEN MESON_TAC[]);;
let SOURCE_IOTA_RESIDUAL_GRADED = prove
 (`!S cval env phi rho d A B a. source_frame d (EForall A B) /\ source_frame d a /\
    GradedDenoted S cval env (source_readAt d (EForall A B)) phi rho /\ GradedDenoted S cval env (source_readAt d a) phi rho /\
    st_mem S (interp S cval env (source_readAt d a) phi rho) (interp S cval env (source_readAt d A) phi rho) ==>
    GradedDenoted S cval env (source_readAt d (source_inst1 a 0 B)) phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 a 0 B) = inst0 (source_closeN d 1 B) (source_readAt d a)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_RESIDUAL_READ THEN EXISTS_TAC `A:kexpr` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GRADED_INST0] THEN
  UNDISCH_TAC `GradedDenoted S cval env (source_readAt d (EForall A B)) phi rho` THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE] THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_MESON_TAC[]);;
let SOURCE_IOTA_FIT = new_recursive_definition list_RECURSION
 `(!S cval env phi d rho ty. source_iotaFit [] S cval env phi d rho ty <=> T) /\
  (!a args S cval env phi d rho ty. source_iotaFit (CONS a args) S cval env phi d rho ty <=>
    ?A B. ty = EForall A B /\ GradedDenoted S cval env (source_readAt d a) phi rho /\
      st_mem S (interp S cval env (source_readAt d a) phi rho) (interp S cval env (source_readAt d A) phi rho) /\
      source_iotaFit args S cval env phi d rho (source_inst1 a 0 B))`;;
let SOURCE_CERTIFIED_SPINE_FIT = prove
 (`!args S cval r env phi d Gamma rho ty.
    (!a ta. source_call_infer r env d a = INR ta ==> source_fullClaim S cval env phi d a ta) /\
    (!a b. source_call_defeq r env d a b = INR T ==> source_defeqClaim S cval env phi d a b) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
    ALL (source_iotaGood S cval env phi d Gamma rho) args /\ GradedDenoted S cval env (source_readAt d ty) phi rho /\
    source_certifiedSpine args r env d ty ==> source_iotaFit args S cval env phi d rho ty`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CERTIFIED_SPINE; SOURCE_IOTA_FIT; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ty = EForall A B` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho A` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IOTA_GOOD_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt d h) phi rho /\
    st_mem S (interp S cval env (source_readAt d h) phi rho) (interp S cval env (source_readAt d A) phi rho)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_ARGUMENT_TYPED THEN MAP_EVERY EXISTS_TAC [`ta:kexpr`; `Gamma:kexpr list`] THEN
    ASM_MESON_TAC[SOURCE_IOTA_GOOD; SOURCE_IOTA_DOMAIN_GRADED]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`A:kexpr`; `B:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `r:source_calls` THEN EXISTS_TAC `Gamma:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_IOTA_GOOD_RESIDUAL; SOURCE_IOTA_RESIDUAL_GRADED; SOURCE_IOTA_GOOD]);;
let SOURCE_IOTA_CERTIFIED_FIT = prove
 (`!S cval r env phi d Gamma rho ty args.
    (!a ta. source_call_infer r env d a = INR ta ==> source_fullClaim S cval env phi d a ta) /\
    (!a b. source_call_defeq r env d a b = INR T ==> source_defeqClaim S cval env phi d a b) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
    ALL (source_iotaGood S cval env phi d Gamma rho) args /\ GradedDenoted S cval env (source_readAt d ty) phi rho /\
    source_iotaCertsFull args r env d ty = INR T ==> source_iotaFit args S cval env phi d rho ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_CERTS_FULL_SUCCESS] THEN
  MATCH_ACCEPT_TAC(ISPECL [`args:kexpr list`; `S:st_ops`; `cval:kname->(kname->num)->V`; `r:source_calls`; `env:kenv`;
    `phi:kname->num`; `d:num`; `Gamma:kexpr list`; `rho:num->V`; `ty:kexpr`] SOURCE_CERTIFIED_SPINE_FIT));;
let SOURCE_IOTA_FIT_TELEFIT = prove
 (`!args S cval env phi d rho ty. source_iotaFit args S cval env phi d rho ty /\ source_frame d ty /\
    ALL (source_frame d) args /\ source_teleArity (LENGTH args) ty ==>
    ?rest. teleFit S cval env phi rho (source_readAt d ty) (MAP (\a. interp S cval env (source_readAt d a) phi rho) args) rest`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_IOTA_FIT; ALL; LENGTH; MAP] THENL
   [MESON_TAC[CONJUNCT1 teleFit_RULES]; ALL_TAC] THEN
  POP_ASSUM(fun ih ->
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `ty = EForall A B` THEN DISCH_THEN SUBST_ALL_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS] (ASSUME `source_frame d (EForall A B)`)) THEN
  SUBGOAL_THEN `source_teleArity (LENGTH (t:kexpr list)) B` ASSUME_TAC THENL
   [UNDISCH_TAC `source_teleArity (SUC (LENGTH (t:kexpr list))) (EForall A B)` THEN REWRITE_TAC[SOURCE_TELE_ARITY]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d (source_inst1 h 0 B) /\ source_teleArity (LENGTH (t:kexpr list)) (source_inst1 h 0 B)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_TELE_ARITY_INSTANTIATE THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `?rest. teleFit S cval env phi rho (source_readAt d (source_inst1 h 0 B))
    (MAP (\a. interp S cval env (source_readAt d a) phi rho) t) rest` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`; `rho:num->V`; `source_inst1 h 0 B`] ih) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `rest:V` THEN REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; GSYM ONE; SOURCE_TELEFIT_PI_EQ] THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_teleArity (LENGTH (MAP (\a. interp S cval env (source_readAt d a) phi rho) t)) (source_closeN d 1 B)` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_MAP] THEN MATCH_MP_TAC SOURCE_TELE_ARITY_CLOSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 h 0 B) = inst0 (source_closeN d 1 B) (source_readAt d h)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_RESIDUAL_READ THEN EXISTS_TAC `A:kexpr` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `teleFit S cval env phi rho (source_readAt d (source_inst1 h 0 B)) (MAP (\a. interp S cval env (source_readAt d a) phi rho) t) rest` THEN
  ASM_SIMP_TAC[SOURCE_TELEFIT_INST0]));;
let SOURCE_IOTA_RUN_TELEFIT = prove
 (`!S cval r env phi d Gamma rho ty args.
    (!a ta. source_call_infer r env d a = INR ta ==> source_fullClaim S cval env phi d a ta) /\
    (!a b. source_call_defeq r env d a b = INR T ==> source_defeqClaim S cval env phi d a b) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
    ALL (source_iotaGood S cval env phi d Gamma rho) args /\ GradedDenoted S cval env (source_readAt d ty) phi rho /\
    source_teleArity (LENGTH args) ty /\ source_iotaCertsFull args r env d ty = INR T ==>
    ?rest. teleFit S cval env phi rho (source_readAt d ty) (MAP (\a. interp S cval env (source_readAt d a) phi rho) args) rest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_IOTA_FIT_TELEFIT THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_CERTIFIED_FIT THEN MAP_EVERY EXISTS_TAC [`r:source_calls`; `Gamma:kexpr list`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_IOTA_GOOD];
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM; SOURCE_IOTA_GOOD]]);;
let source_iota_fit_theorems = [
 "SOURCE_IOTA_GOOD_DOMAIN",SOURCE_IOTA_GOOD_DOMAIN;
 "SOURCE_IOTA_GOOD_RESIDUAL",SOURCE_IOTA_GOOD_RESIDUAL;
 "SOURCE_IOTA_RESIDUAL_READ",SOURCE_IOTA_RESIDUAL_READ;
 "SOURCE_IOTA_DOMAIN_GRADED",SOURCE_IOTA_DOMAIN_GRADED;
 "SOURCE_IOTA_RESIDUAL_GRADED",SOURCE_IOTA_RESIDUAL_GRADED;
 "SOURCE_CERTIFIED_SPINE_FIT",SOURCE_CERTIFIED_SPINE_FIT;
 "SOURCE_IOTA_CERTIFIED_FIT",SOURCE_IOTA_CERTIFIED_FIT;
 "SOURCE_IOTA_FIT_TELEFIT",SOURCE_IOTA_FIT_TELEFIT;
 "SOURCE_IOTA_RUN_TELEFIT",SOURCE_IOTA_RUN_TELEFIT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE IOTA FIT VERIFIED] %s\n%!" name) source_iota_fit_theorems;;
