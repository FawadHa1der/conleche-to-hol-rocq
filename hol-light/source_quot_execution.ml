(* Exact installed Quot iota executions. The strict-sort branch intentionally
   makes no comparison of the constructor's universes or parameters. Its
   semantic proof must derive the needed domains from graded spines. *)
open Con_leche;;
open Level_compare;;
open Level_zeroness;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_iota;;
open Source_major;;
open Plain_rule;;
let SOURCE_QUOT_LIFT_RULE = new_definition
 `source_quotLiftRule = HD (match q_liftRaw with CIRec cv mI rP rules -> rules | _ -> [])`;;
let SOURCE_QUOT_IND_RULE = new_definition
 `source_quotIndRule = HD (match q_indRaw with CIRec cv mI rP rules -> rules | _ -> [])`;;
let SOURCE_QUOT_LIFT_RHS = new_definition `source_quotLiftRhs = rr_rhs source_quotLiftRule`;;
let SOURCE_QUOT_IND_RHS = new_definition `source_quotIndRhs = rr_rhs source_quotIndRule`;;
let SOURCE_QUOT_INSTALLED_LOOKUPS = prove
 (`!env. Env_find (q_installedEnv env) quotName = SOME q_raw /\
    Env_find (q_installedEnv env) quotMkName = SOME q_mkRaw /\
    Env_find (q_installedEnv env) quotLiftName = SOME q_liftRaw /\
    Env_find (q_installedEnv env) quotIndName = SOME q_indRaw /\
    Env_find (q_installedEnv env) quotSoundName = SOME q_soundRaw`,
  GEN_TAC THEN REWRITE_TAC[q_installedEnv; q_formerEnv; q_mkEnv; q_liftEnv; q_indEnv; n_add; ENV_FIND; env_consts;
    find_const; q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_soundRaw; ci_name; toConstantVal; cv_name] THEN REWRITE_TAC[Q_NAMES; EQ_SYM_EQ]);;
let SOURCE_PREPARE_QUOT_MK = prove
 (`!mode r env d c rules us A R a. source_prepareMajor mode r (q_installedEnv env) d c rules
    (mkAppN (EConst quotMkName us) [A;R;a]) = INR (mkAppN (EConst quotMkName us) [A;R;a])`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PREPARE_CTOR THEN
  REWRITE_TAC[SOURCE_IS_CTOR_APP; mkAppN; getAppFn; SOURCE_QUOT_INSTALLED_LOOKUPS; q_mkRaw]);;
let source_quot_run_rewrites = [SOURCE_RUN_IOTA; SOURCE_IOTA_REC; SOURCE_IOTA_PREPARED; SOURCE_PREPARE_QUOT_MK;
 (REWRITE_RULE[mkAppN] SOURCE_PREPARE_QUOT_MK); SOURCE_FIND_REC_RULE; SOURCE_PEEL_PIS; Source_list_inst.SOURCE_NTH; SOURCE_BIND_INR;
 SOURCE_QUOT_INSTALLED_LOOKUPS; SOURCE_QUOT_LIFT_RULE; SOURCE_QUOT_IND_RULE; SOURCE_QUOT_LIFT_RHS; SOURCE_QUOT_IND_RHS;
 q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_liftType; q_indType; q_mkType; q_type;
 q_ap2; q_ap3; q_rel; q_quotConst; q_mkConst; cv_type; cv_lparams; toConstantVal;
 rr_ctor; rr_k; rr_nfields; rr_ctorParams; rr_fire; rr_rhs; HD;
 mkAppN; getAppFn; getAppArgs; APPEND; LENGTH; MAP; rule_take; rule_drop;
 FST; SND; LET_DEF; LET_END_DEF; distinctness "option"; injectivity "option"];;
let source_quot_run_tac = REPEAT GEN_TAC THEN REWRITE_TAC source_quot_run_rewrites THEN CONV_TAC NUM_REDUCE_CONV THEN
 REWRITE_TAC ((List.map (fun n -> num_CONV (mk_small_numeral n)) [6;5;4;3;2;1]) @ source_quot_run_rewrites) THEN
 CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC source_quot_run_rewrites;;
let SOURCE_QUOT_LIFT_RUN_DECOMPOSE = prove
 (`!r env d u v u' A R D f h A' R' a. source_runIota SourceVerified r (q_installedEnv env) d
    (mkAppN (EConst quotLiftName [u;v]) [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) =
    source_bind (source_fireCheck SourceVerified r (q_installedEnv env) d (toConstantVal q_liftRaw) 5 5
      source_quotLiftRule (toConstantVal q_mkRaw) [u;v] [u']
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]] [A';R';a])
      (\ok. if ok then INR (SOME (mkAppN (source_instantiateLevels [uParamName;vParamName] [u;v] source_quotLiftRhs)
        [A;R;D;f;h;a])) else INR NONE)`, source_quot_run_tac);;
let SOURCE_QUOT_IND_RUN_DECOMPOSE = prove
 (`!r env d u u' A R motive f A' R' a. source_runIota SourceVerified r (q_installedEnv env) d
    (mkAppN (EConst quotIndName [u]) [A;R;motive;f;mkAppN (EConst quotMkName [u']) [A';R';a]]) =
    source_bind (source_fireCheck SourceVerified r (q_installedEnv env) d (toConstantVal q_indRaw) 4 4
      source_quotIndRule (toConstantVal q_mkRaw) [u] [u']
      [A;R;motive;f;mkAppN (EConst quotMkName [u']) [A';R';a]] [A';R';a])
      (\ok. if ok then INR (SOME (mkAppN (source_instantiateLevels [uParamName] [u] source_quotIndRhs)
        [A;R;motive;f;a])) else INR NONE)`, source_quot_run_tac);;
let source_quot_strict_rewrites = [SOURCE_FIRE_CHECK; SOURCE_REC_FIRE_COMPARANDS; SOURCE_IOTA_CASE3;
 SOURCE_IOTA_CTOR_NEVER_PROP; SOURCE_CAPS_NEVER_ZERO; SOURCE_PI_RESULT; SOURCE_VERIFIED_CHECKS;
 UC_SUBST_PW; UC_PW_BIND; UC_PW_BIND_LIST; UC_PW_INTER; UC_ZERONESS; UC_SUBST; UC_SUBST_GO; UC_SUBST_HEAD;
 caps_sortZ; q_u; SOURCE_BIND_INR] @ source_quot_run_rewrites;;
let SOURCE_QUOT_LIFT_STRICT_FIRES = prove
 (`!r env d u v u' A R D f h A' R' a. source_runIota SourceVerified r (q_installedEnv env) d
    (mkAppN (EConst quotLiftName [LSucc u;v]) [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) =
    INR (SOME (mkAppN (source_instantiateLevels [uParamName;vParamName] [LSucc u;v] source_quotLiftRhs) [A;R;D;f;h;a]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_QUOT_LIFT_RUN_DECOMPOSE] THEN REWRITE_TAC source_quot_strict_rewrites);;
let SOURCE_QUOT_IND_STRICT_FIRES = prove
 (`!r env d u u' A R motive f A' R' a. source_runIota SourceVerified r (q_installedEnv env) d
    (mkAppN (EConst quotIndName [LSucc u]) [A;R;motive;f;mkAppN (EConst quotMkName [u']) [A';R';a]]) =
    INR (SOME (mkAppN (source_instantiateLevels [uParamName] [LSucc u] source_quotIndRhs) [A;R;motive;f;a]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_QUOT_IND_RUN_DECOMPOSE] THEN REWRITE_TAC source_quot_strict_rewrites);;
let source_quot_execution_theorems = [
 "SOURCE_QUOT_INSTALLED_LOOKUPS",SOURCE_QUOT_INSTALLED_LOOKUPS;
 "SOURCE_PREPARE_QUOT_MK",SOURCE_PREPARE_QUOT_MK;
 "SOURCE_QUOT_LIFT_RUN_DECOMPOSE",SOURCE_QUOT_LIFT_RUN_DECOMPOSE;
 "SOURCE_QUOT_IND_RUN_DECOMPOSE",SOURCE_QUOT_IND_RUN_DECOMPOSE;
 "SOURCE_QUOT_LIFT_STRICT_FIRES",SOURCE_QUOT_LIFT_STRICT_FIRES;
 "SOURCE_QUOT_IND_STRICT_FIRES",SOURCE_QUOT_IND_STRICT_FIRES];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT EXECUTION VERIFIED] %s\n%!" name) source_quot_execution_theorems;;
