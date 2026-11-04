(* The source wrapper-backed telescope reader tracks the actual sort of a
   graded non-point application. No reader correctness premise is supplied. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
open Graded_kernel;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_prop_read;;
open Source_prop_wrappers;;
open Source_identity_unwrap;;
open Source_iota_fit;;
let SOURCE_TYPE_UNWRAP = prove
 (`!fuel S cval env phi d Gamma rho ty. SetTheory S /\ GradedEnvModel S env cval /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
    source_gradedTy S cval env phi rho (source_readAt d ty) ==>
    source_iotaGood S cval env phi d Gamma rho (source_unwrapIdDefs env fuel ty) /\
    source_gradedTy S cval env phi rho (source_readAt d (source_unwrapIdDefs env fuel ty)) /\
    interp S cval env (source_readAt d ty) phi rho=interp S cval env (source_readAt d (source_unwrapIdDefs env fuel ty)) phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fuel:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`ty:kexpr`] SOURCE_IDENTITY_BOUNDED) THEN
  ASM_REWRITE_TAC[SOURCE_RED_CLAIM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_IOTA_GOOD; SOURCE_GRADEDTY]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt d (source_unwrapIdDefs env fuel ty)) phi rho /\
    interp S cval env (source_readAt d ty) phi rho=interp S cval env (source_readAt d (source_unwrapIdDefs env fuel ty)) phi rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_IOTA_GOOD; SOURCE_GRADEDTY] THEN
  ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]);;
let SOURCE_PEEL_SORT_STEP = prove
 (`!env n ty u. source_peelPisW env (SUC n) ty=SOME(ESort u) ==>
    ?A B. source_unwrapIdDefs env 4 ty=EForall A B /\ source_peelPisW env n B=SOME(ESort u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PEEL_SUCC] THEN
  MP_TAC(ISPEC `source_unwrapIdDefs env 4 ty` (cases "kexpr")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_TYPED_SPINE_STEP = prove
 (`!args S cval env phi rho f a A B. SetTheory S /\
    GradedDenoted S cval env (mkAppN f (CONS a args)) phi rho /\
    ~(interp S cval env (mkAppN f (CONS a args)) phi rho=st_pt S) /\
    st_mem S (interp S cval env f phi rho) (st_piV S A B) ==>
    GradedDenoted S cval env a phi rho /\ st_mem S (interp S cval env a phi rho) A /\
    st_mem S (interp S cval env (EApp f a) phi rho) (B (interp S cval env a phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`CONS (a:kexpr) args`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`f:kexpr`] GRADED_SPINE_INV) THEN
  ASM_REWRITE_TAC[ALL; MAP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[interp] THEN
  MP_TAC(ISPECL [`S:st_ops`;`interp S cval env f phi rho`;`interp S cval env a phi rho`;
    `MAP (\e. interp S cval env e phi rho) args`;`A:V`;`B:V->V`] SPINE_SLOTS_TYPED_CONS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SPINE_INTERP_APPS; MAP]);;
let SOURCE_FORMER_RESIDUAL_TYPE = prove
 (`!S cval env phi d Gamma rho A B a. source_iotaGood S cval env phi d Gamma rho (EForall A B) /\
    source_iotaGood S cval env phi d Gamma rho a /\ source_gradedTy S cval env phi rho (source_readAt d (EForall A B)) /\
    GradedDenoted S cval env (source_readAt d a) phi rho /\
    st_mem S (interp S cval env (source_readAt d a) phi rho) (interp S cval env (source_readAt d A) phi rho) ==>
    source_gradedTy S cval env phi rho (source_readAt d (source_inst1 a 0 B))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_GRADEDTY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_RESIDUAL_GRADED THEN EXISTS_TAC `A:kexpr` THEN ASM_MESON_TAC[SOURCE_IOTA_GOOD; SOURCE_GRADEDTY]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 a 0 B)=inst0 (source_closeN d 1 B) (source_readAt d a)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_RESIDUAL_READ THEN EXISTS_TAC `A:kexpr` THEN ASM_MESON_TAC[SOURCE_IOTA_GOOD]; ALL_TAC] THEN
  REWRITE_TAC[INTERP_INST0] THEN
  UNDISCH_TAC `source_gradedTy S cval env phi rho (source_readAt d (EForall A B))` THEN
  REWRITE_TAC[SOURCE_GRADEDTY; SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE] THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_MESON_TAC[]);;
let source_type_former_theorems = [
 "SOURCE_TYPE_UNWRAP",SOURCE_TYPE_UNWRAP;
 "SOURCE_PEEL_SORT_STEP",SOURCE_PEEL_SORT_STEP;
 "SOURCE_TYPED_SPINE_STEP",SOURCE_TYPED_SPINE_STEP;
 "SOURCE_FORMER_RESIDUAL_TYPE",SOURCE_FORMER_RESIDUAL_TYPE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE TYPE FORMER VERIFIED] %s\n%!" name) source_type_former_theorems;;
