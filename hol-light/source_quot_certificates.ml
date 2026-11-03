(* Successful full constructor certificates establish all Quot.mk domains.
   The telescope is the exact stored constructor type, including Prop. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_syntax;;
open Source_frame;;
open Source_context;;
open Source_claims;;
open Source_parameters;;
open Source_constants;;
open Source_inference;;
open Source_iota;;
open Source_iota_fit;;
open Source_telescope;;
open Quot_rule_values;;
let SOURCE_QUOT_MK_TY = new_definition
 `source_quotMkTy u = source_instantiateLevels [uParamName] [u] q_mkType`;;
let SOURCE_QUOT_MK_CLOSED_RAW = prove
 (`source_closedWithParams [uParamName] q_mkType`,
  REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS; q_mkType; q_rel; q_ap2; q_quotConst; q_u;
    SOURCE_EXPR_PARAMS; SOURCE_LEVEL_PARAMS; SOURCE_FVARRANGE; SOURCE_BVARBOUND; ALL; MEM] THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_QUOT_MK_TYPE_LEVELS = prove
 (`!u. source_quotMkTy u = instL [uParamName] [u] q_mkType`,
  REWRITE_TAC[SOURCE_QUOT_MK_TY] THEN GEN_TAC THEN MATCH_MP_TAC SOURCE_INSTANTIATE_LEVELS_LEGACY THEN
  REWRITE_TAC[LENGTH] THEN MESON_TAC[SOURCE_QUOT_MK_CLOSED_RAW; SOURCE_CLOSED_WITH_PARAMS]);;
let SOURCE_QUOT_MK_TYPE_CLOSED = prove
 (`!u. source_fvarRange (source_quotMkTy u) = 0 /\ source_bvarBound (source_quotMkTy u) = 0`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_QUOT_MK_TY] THEN MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN
  REWRITE_TAC[SOURCE_QUOT_MK_CLOSED_RAW; LENGTH]);;
let SOURCE_QUOT_MK_TYPE_READ = prove
 (`!u d. source_readAt d (source_quotMkTy u) = instL [uParamName] [u] q_mkType`,
  SIMP_TAC[SOURCE_READ_AT; SOURCE_CLOSE_NO_FVARS; SOURCE_QUOT_MK_TYPE_CLOSED; SOURCE_QUOT_MK_TYPE_LEVELS]);;
let SOURCE_QUOT_MK_TYPE_GOOD = prove
 (`!S cval env phi d Gamma rho u. LENGTH Gamma = d ==>
    source_iotaGood S cval env phi d Gamma rho (source_quotMkTy u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_QUOT_MK_TYPE_CLOSED];
    ASM_SIMP_TAC[SOURCE_CTXOKS; SOURCE_LEAVESGR; SOURCE_ZERO_RANGE_LEAVES; SOURCE_QUOT_MK_TYPE_CLOSED; MEM]]);;
let SOURCE_QUOT_MK_TYPE_GRADED = prove
 (`!S cval env phi rho d u. GradedEnvModel S env cval /\ Env_find env quotMkName = SOME q_mkRaw ==>
    GradedDenoted S cval env (source_readAt d (source_quotMkTy u)) phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_QUOT_MK_TYPE_READ] THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `quotMkName`; `q_mkRaw`;
    `phi:kname->num`; `rho:num->V`; `[u:klevel]`] GEM_TYPE) THEN
  ASM_REWRITE_TAC[q_mkRaw; toConstantVal; cv_type; cv_lparams; LENGTH] THEN MESON_TAC[]);;
let SOURCE_QUOT_MK_TYPE_ARITY = prove
 (`!u. source_teleArity 3 (source_quotMkTy u)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_QUOT_MK_TY; q_mkType; SOURCE_INSTANTIATELEVELS;
    num_CONV `3`; num_CONV `2`; ONE; SOURCE_TELE_ARITY]);;
let SOURCE_QUOT_MK_CERTIFICATE_DOMAINS = prove
 (`!S cval r env phi d Gamma rho u A R a. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env quotMkName = SOME q_mkRaw /\
    (!e ty. source_call_infer r env d e = INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!x y. source_call_defeq r env d x y = INR T ==> source_defeqClaim S cval env phi d x y) /\
    GSat S cval env Gamma phi rho /\ ALL (source_iotaGood S cval env phi d Gamma rho) [A;R;a] /\
    source_iotaCertsFull [A;R;a] r env d (source_quotMkTy u) = INR T ==>
    st_mem S (interp S cval env (source_readAt d A) phi rho) (st_typeU S (Level_eval phi u)) /\
    st_mem S (interp S cval env (source_readAt d R) phi rho) (c_relSpace (st_core S) (interp S cval env (source_readAt d A) phi rho)) /\
    st_mem S (interp S cval env (source_readAt d a) phi rho) (interp S cval env (source_readAt d A) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (Gamma:kexpr list) = d` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL; SOURCE_IOTA_GOOD; SOURCE_CTXOKS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `r:source_calls`; `env:kenv`; `phi:kname->num`;
    `d:num`; `Gamma:kexpr list`; `rho:num->V`; `source_quotMkTy u`; `[A:kexpr;R;a]`] SOURCE_IOTA_RUN_TELEFIT) THEN
  ASM_SIMP_TAC[SOURCE_QUOT_MK_TYPE_GOOD; SOURCE_QUOT_MK_TYPE_GRADED; LENGTH; GSYM ONE;
    GSYM (num_CONV `2`); GSYM (num_CONV `3`); SOURCE_QUOT_MK_TYPE_ARITY] THEN
  REWRITE_TAC[SOURCE_QUOT_MK_TYPE_READ; SOURCE_TELEFIT_LEVELS; MAP] THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:V` ASSUME_TAC) THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `Level_substFn phi [uParamName] [u]`; `rho:num->V`;
    `interp S cval env (source_readAt d A) phi rho`; `interp S cval env (source_readAt d R) phi rho`;
    `interp S cval env (source_readAt d a) phi rho`; `rest:V`] QUOT_MK_FIT_DOMAINS) THEN
  ASM_REWRITE_TAC[LEVEL_SUBSTFN_UPARAM_SINGLE]);;
let source_quot_certificates_theorems = [
 "SOURCE_QUOT_MK_CLOSED_RAW",SOURCE_QUOT_MK_CLOSED_RAW;
 "SOURCE_QUOT_MK_TYPE_LEVELS",SOURCE_QUOT_MK_TYPE_LEVELS;
 "SOURCE_QUOT_MK_TYPE_CLOSED",SOURCE_QUOT_MK_TYPE_CLOSED;
 "SOURCE_QUOT_MK_TYPE_READ",SOURCE_QUOT_MK_TYPE_READ;
 "SOURCE_QUOT_MK_TYPE_GOOD",SOURCE_QUOT_MK_TYPE_GOOD;
 "SOURCE_QUOT_MK_TYPE_GRADED",SOURCE_QUOT_MK_TYPE_GRADED;
 "SOURCE_QUOT_MK_TYPE_ARITY",SOURCE_QUOT_MK_TYPE_ARITY;
 "SOURCE_QUOT_MK_CERTIFICATE_DOMAINS",SOURCE_QUOT_MK_CERTIFICATE_DOMAINS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT CERTIFICATES VERIFIED] %s\n%!" name) source_quot_certificates_theorems;;
