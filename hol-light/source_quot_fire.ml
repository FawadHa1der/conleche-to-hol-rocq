(* Exact Quot.lift firing yields the semantic guard used by reduction.
   Both verified modes use the source's existing full constructor checks. *)
open Con_leche;;
open Level_compare;;
open Level_zeroness;;
open Spine_model;;
open Graded_kernel;;
open Source_lambda;;
open Source_claims;;
open Source_inference;;
open Source_iota;;
open Source_iota_fit;;
open Source_major;;
open Source_quot_execution;;
open Source_quot_certificates;;
let SOURCE_QUOT_CASE3_EXACT = prove
 (`!env u. Env_find env quotName = SOME q_raw ==>
    (source_iotaCase3 env source_quotLiftRule (toConstantVal q_mkRaw) [u] <=> ~(uc_zeroness u = NONE))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_IOTA_CASE3; SOURCE_IOTA_CTOR_NEVER_PROP; SOURCE_CAPS_NEVER_ZERO;
    SOURCE_QUOT_LIFT_RULE; q_liftRaw; HD; rr_k; q_mkRaw; toConstantVal; cv_type; q_mkType;
    SOURCE_PI_RESULT; q_ap2; q_quotConst; getAppFn; q_raw; cv_lparams; caps_sortZ; LENGTH;
    UC_SUBST_PW; UC_PW_BIND; UC_PW_BIND_LIST; UC_SUBST_GO; UC_SUBST_HEAD; UC_PW_INTER_NIL]);;
let SOURCE_QUOT_CASE3_FALSE_NONZERO = prove
 (`!env u phi. Env_find env quotName = SOME q_raw /\
    ~(source_iotaCase3 env source_quotLiftRule (toConstantVal q_mkRaw) [u]) ==> ~(Level_eval phi u = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `uc_zeroness u = NONE` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_QUOT_CASE3_EXACT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`u:klevel`; `phi:kname->num`] UC_ZERONESS_HOLDS) THEN ASM_REWRITE_TAC[UC_PW_HOLDS]);;
let SOURCE_QUOT_LIFT_COMPARANDS = prove
 (`!u v A R D f h major. source_recFireComparands source_quotLiftRule (cv_lparams (toConstantVal q_liftRaw)) [u;v]
    (cv_lparams (toConstantVal q_mkRaw)) [A;R;D;f;h;major] 5 = ([u],[A;R])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS; SOURCE_QUOT_LIFT_RULE; q_liftRaw; q_mkRaw;
    toConstantVal; cv_lparams; HD; rr_fire; rr_ctorParams; MAP; UC_SUBST; UC_SUBST_GO; UC_SUBST_HEAD;
    num_CONV `2`; ONE; rule_take]);;
let SOURCE_QUOT_LIFT_FIRE_CERTIFICATES = prove
 (`!mode r env d u v u' A R D f h A' R' a. source_verifiedChecks mode /\
    source_iotaCase3 env source_quotLiftRule (toConstantVal q_mkRaw) [u] /\
    source_fireCheck mode r env d (toConstantVal q_liftRaw) 5 5 source_quotLiftRule (toConstantVal q_mkRaw) [u;v] [u']
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]] [A';R';a] = INR T ==>
    uc_equivList [u'] [u] = SOME T /\ source_iotaCertsFull [A';R';a] r env d (source_quotMkTy u') = INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`mode:source_mode`; `r:source_calls`; `env:kenv`; `d:num`; `toConstantVal q_liftRaw`; `5`; `5`;
    `source_quotLiftRule`; `toConstantVal q_mkRaw`; `[u:klevel;v]`; `[u':klevel]`;
    `[A:kexpr;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]`; `[A':kexpr;R';a]`; `([u:klevel],[A:kexpr;R])`]
    SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
  ASM_REWRITE_TAC[SOURCE_QUOT_LIFT_COMPARANDS; FST; SND] THEN
  REWRITE_TAC[q_mkRaw; toConstantVal; cv_lparams; cv_type; GSYM SOURCE_QUOT_MK_TY] THEN MESON_TAC[]);;
let SOURCE_QUOT_LIFT_FIRE_GUARD = prove
 (`!S cval mode r env phi d Gamma rho u v u' A R D f h A' R' a.
    SetTheory S /\ GradedEnvModel S env cval /\ Env_find env quotName = SOME q_raw /\ Env_find env quotMkName = SOME q_mkRaw /\
    source_verifiedChecks mode /\
    (!e ty. source_call_infer r env d e = INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!x y. source_call_defeq r env d x y = INR T ==> source_defeqClaim S cval env phi d x y) /\
    GSat S cval env Gamma phi rho /\ ALL (source_iotaGood S cval env phi d Gamma rho) [A';R';a] /\
    source_fireCheck mode r env d (toConstantVal q_liftRaw) 5 5 source_quotLiftRule (toConstantVal q_mkRaw) [u;v] [u']
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]] [A';R';a] = INR T ==>
    ~(Level_eval phi u = 0) \/ (Level_eval phi u' = Level_eval phi u /\
      st_mem S (interp S cval env (source_readAt d A') phi rho) (st_typeU S (Level_eval phi u')) /\
      st_mem S (interp S cval env (source_readAt d R') phi rho)
        (c_relSpace (st_core S) (interp S cval env (source_readAt d A') phi rho)) /\
      st_mem S (interp S cval env (source_readAt d a) phi rho) (interp S cval env (source_readAt d A') phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `source_iotaCase3 env source_quotLiftRule (toConstantVal q_mkRaw) [u]` THENL
   [DISJ2_TAC; DISJ1_TAC THEN ASM_MESON_TAC[SOURCE_QUOT_CASE3_FALSE_NONZERO]] THEN
  SUBGOAL_THEN `uc_equivList [u'] [u] = SOME T /\ source_iotaCertsFull [A';R';a] r env d (source_quotMkTy u') = INR T`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_QUOT_LIFT_FIRE_CERTIFICATES]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`[u':klevel]`; `[u:klevel]`] UC_EQUIVLIST_SOUND) THEN
    ASM_REWRITE_TAC[MAP; injectivity "list"] THEN MESON_TAC[];
    MATCH_MP_TAC SOURCE_QUOT_MK_CERTIFICATE_DOMAINS THEN
    MAP_EVERY EXISTS_TAC [`r:source_calls`; `Gamma:kexpr list`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_QUOT_PREPARE_MK_GENERAL = prove
 (`!mode r env d c rules us A R a. Env_find env quotMkName = SOME q_mkRaw ==>
    source_prepareMajor mode r env d c rules (mkAppN (EConst quotMkName us) [A;R;a]) =
      INR (mkAppN (EConst quotMkName us) [A;R;a])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_PREPARE_CTOR THEN
  ASM_REWRITE_TAC[SOURCE_IS_CTOR_APP; mkAppN; getAppFn; q_mkRaw]);;
let SOURCE_QUOT_LIFT_RUN_GENERAL = prove
 (`!mode r env d u v u' A R D f h A' R' a.
    Env_find env quotMkName = SOME q_mkRaw /\ Env_find env quotLiftName = SOME q_liftRaw ==>
    source_runIota mode r env d (mkAppN (EConst quotLiftName [u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) =
    source_bind (source_fireCheck mode r env d (toConstantVal q_liftRaw) 5 5 source_quotLiftRule (toConstantVal q_mkRaw) [u;v] [u']
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]] [A';R';a])
      (\ok. if ok then INR (SOME (mkAppN (source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs)
        [A;R;D;f;h;a])) else INR NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC(SOURCE_QUOT_PREPARE_MK_GENERAL::(REWRITE_RULE[mkAppN] SOURCE_QUOT_PREPARE_MK_GENERAL)::source_quot_run_rewrites) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC((List.map (fun n -> num_CONV (mk_small_numeral n)) [6;5;4;3;2;1]) @
    [SOURCE_QUOT_PREPARE_MK_GENERAL; REWRITE_RULE[mkAppN] SOURCE_QUOT_PREPARE_MK_GENERAL] @ source_quot_run_rewrites) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC source_quot_run_rewrites);;
let source_quot_fire_theorems = [
 "SOURCE_QUOT_CASE3_EXACT",SOURCE_QUOT_CASE3_EXACT;
 "SOURCE_QUOT_CASE3_FALSE_NONZERO",SOURCE_QUOT_CASE3_FALSE_NONZERO;
 "SOURCE_QUOT_LIFT_COMPARANDS",SOURCE_QUOT_LIFT_COMPARANDS;
 "SOURCE_QUOT_LIFT_FIRE_CERTIFICATES",SOURCE_QUOT_LIFT_FIRE_CERTIFICATES;
 "SOURCE_QUOT_LIFT_FIRE_GUARD",SOURCE_QUOT_LIFT_FIRE_GUARD;
 "SOURCE_QUOT_PREPARE_MK_GENERAL",SOURCE_QUOT_PREPARE_MK_GENERAL;
 "SOURCE_QUOT_LIFT_RUN_GENERAL",SOURCE_QUOT_LIFT_RUN_GENERAL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT FIRE VERIFIED] %s\n%!" name) source_quot_fire_theorems;;
