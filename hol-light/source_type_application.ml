(* Actual wrapper-backed Pi peeling, followed through every graded argument. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_prop_read;;
open Source_prop_wrappers;;
open Source_iota_fit;;
open Source_type_former;;
let SOURCE_FORMER_APPLICATION = prove
 (`!args S cval env phi d Gamma rho ty head u. SetTheory S /\ GradedEnvModel S env cval /\
    (!c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
    source_gradedTy S cval env phi rho (source_readAt d ty) /\
    st_mem S (interp S cval env head phi rho) (interp S cval env (source_readAt d ty) phi rho) /\
    ALL (source_iotaGood S cval env phi d Gamma rho) args /\
    GradedDenoted S cval env (mkAppN head (MAP (source_readAt d) args)) phi rho /\
    ~(interp S cval env (mkAppN head (MAP (source_readAt d) args)) phi rho=st_pt S) /\
    source_peelPisW env (LENGTH args) ty=SOME(ESort u) ==>
    st_mem S (interp S cval env (mkAppN head (MAP (source_readAt d) args)) phi rho) (st_typeU S (Level_eval phi u))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[MAP; LENGTH; mkAppN; SOURCE_PEEL_PIS_W; injectivity "option"] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`4`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`ty:kexpr`] SOURCE_TYPE_UNWRAP) THEN
    ASM_REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp] THEN ASM_MESON_TAC[SOURCE_READ_AT]; ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN REWRITE_TAC[MAP; LENGTH; ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`env:kenv`;`LENGTH (t:kexpr list)`;`ty:kexpr`;`u:klevel`] SOURCE_PEEL_SORT_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:kexpr` (X_CHOOSE_THEN `B:kexpr` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`4`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`ty:kexpr`] SOURCE_TYPE_UNWRAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S (interp S cval env head phi rho)
    (st_piV S (interp S cval env (source_readAt d A) phi rho) (\x. interp S cval env (source_closeN d 1 B) phi (vpush x rho)))` ASSUME_TAC THENL
   [SUBGOAL_THEN `interp S cval env (source_readAt d ty) phi rho=interp S cval env (source_readAt d (EForall A B)) phi rho` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `st_mem S (interp S cval env head phi rho) (interp S cval env (source_readAt d ty) phi rho)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`MAP (source_readAt d) t`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `head:kexpr`;`source_readAt d h`;`interp S cval env (source_readAt d A) phi rho`;
    `\x. interp S cval env (source_closeN d 1 B) phi (vpush x rho)`] SOURCE_TYPED_SPINE_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho (source_inst1 h 0 B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_GOOD_RESIDUAL THEN EXISTS_TAC `A:kexpr` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho (source_readAt d (source_inst1 h 0 B))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FORMER_RESIDUAL_TYPE THEN MAP_EVERY EXISTS_TAC [`Gamma:kexpr list`;`A:kexpr`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d (source_inst1 h 0 B)=inst0 (source_closeN d 1 B) (source_readAt d h)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_RESIDUAL_READ THEN EXISTS_TAC `A:kexpr` THEN ASM_MESON_TAC[SOURCE_IOTA_GOOD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;
    `source_inst1 h 0 B`;`EApp head (source_readAt d h)`;`u:klevel`] ih) THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT2 mkAppN); INTERP_INST0] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_PEEL_SORT_INST THEN ASM_REWRITE_TAC[]));;
let source_type_application_theorems = ["SOURCE_FORMER_APPLICATION",SOURCE_FORMER_APPLICATION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE TYPE APPLICATION VERIFIED] %s\n%!" name) source_type_application_theorems;;
