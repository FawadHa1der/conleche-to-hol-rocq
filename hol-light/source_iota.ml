(* Exact constructor-directed firing. Major preparation remains a separately
   implemented operation; soundness must compose it with the firing contracts. *)
open Con_leche;;
open Level_compare;;
open Level_zeroness;;
open Source_syntax;;
open Source_list_inst;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Plain_rule;;
let SOURCE_PEEL_PIS = new_recursive_definition num_RECURSION
 `(!e. source_peelPis 0 e = SOME e) /\
  (!n e. source_peelPis (SUC n) e = match e with EForall A B -> source_peelPis n B | _ -> NONE)`;;
let SOURCE_PI_RESULT = new_recursive_definition expr_RECURSION
 `(!i. source_piResult (EBVar i) = EBVar i) /\ (!i ty. source_piResult (EFVar i ty) = EFVar i ty) /\
  (!u. source_piResult (ESort u) = ESort u) /\ (!c us. source_piResult (EConst c us) = EConst c us) /\
  (!f a. source_piResult (EApp f a) = EApp f a) /\ (!A b. source_piResult (ELam A b) = ELam A b) /\
  (!A B. source_piResult (EForall A B) = source_piResult B) /\ (!A v b. source_piResult (ELet A v b) = ELet A v b) /\
  (!l. source_piResult (ELit l) = ELit l) /\ (!sn i e. source_piResult (EProj sn i e) = EProj sn i e)`;;
let SOURCE_PI_RESIDUAL = new_recursive_definition list_RECURSION
 `(!ty. source_piResidual [] ty = SOME ty) /\
  (!a args ty. source_piResidual (CONS a args) ty = match ty with
    EForall A B -> source_piResidual args (source_inst1 a 0 B) | _ -> NONE)`;;
let SOURCE_INST_SPINE = new_recursive_definition list_RECURSION
 `(!t e. source_instSpine [] t e = e) /\
  (!a args t e. source_instSpine (CONS a args) t e = source_instSpine args (t-1) (source_inst1 a t e))`;;
let SOURCE_CAPS_NEVER_ZERO = new_definition
 `source_capsNeverZero lps us caps <=> uc_substPW lps us (caps_sortZ caps) = NONE`;;
let SOURCE_IOTA_CTOR_NEVER_PROP = new_definition
 `source_iotaCtorNeverProp env cv us <=> match getAppFn (source_piResult (cv_type cv)) with
    EConst tn tus -> (match Env_find env tn with
      SOME (CIIndAll it caps) -> LENGTH (cv_lparams it) = LENGTH us /\ source_capsNeverZero (cv_lparams it) us caps
      | _ -> F) | _ -> F`;;
let SOURCE_IOTA_CASE3 = new_definition
 `source_iotaCase3 env rl cv us <=> ~(rr_k rl) /\ ~(source_iotaCtorNeverProp env cv us)`;;
let SOURCE_REC_RULE_K = new_definition
 `source_recRuleK rules <=> match rules with [rl] -> rr_k rl | _ -> F`;;
let SOURCE_REC_FIRE_COMPARANDS = new_definition
 `source_recFireComparands rl lps us ctorLps args rP = match rr_fire rl with
    FireNested lvls pins -> (MAP (uc_subst lps us) lvls,
      MAP (\p. source_instSpine (rule_take rP args) (rP-1) (source_instantiateLevels lps us p)) pins)
    | FirePlain -> (MAP (\p. uc_subst lps us (LParam p)) ctorLps, rule_take (rr_ctorParams rl) args)`;;
let SOURCE_IOTA_CERTS_FULL = new_recursive_definition list_RECURSION
 `(!r env d ty. source_iotaCertsFull [] r env d ty = INR T) /\
  (!a args r env d ty. source_iotaCertsFull (CONS a args) r env d ty = match ty with
    EForall A B -> source_bind (source_call_infer r env d a) (\ta.
      source_bind (source_call_defeq r env d ta A) (\ok.
        if ok then source_iotaCertsFull args r env d (source_inst1 a 0 B) else INR F)) | _ -> INR F)`;;
let SOURCE_IOTA_INDEX_OK = new_definition
 `source_iotaIndexOk r env d mI rP cnP ty margs idx = if mI = rP then INR T else
    match source_piResidual margs ty with SOME residual -> source_defEqList r env d (rule_drop cnP (getAppArgs residual)) idx | NONE -> INR F`;;
let SOURCE_FIRE_CHECK = new_definition
 `source_fireCheck mode r env d cv mI rP rl cvj us usj args margs =
    let cmp = source_recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP in
    if source_verifiedChecks mode /\ source_iotaCase3 env rl cvj (FST cmp) then
      source_bind (source_liftFueled SourceUniverseMismatch (uc_equivList usj (FST cmp))) (\levelOk.
        if levelOk then source_bind (source_defEqList r env d (rule_take (rr_ctorParams rl) margs) (SND cmp)) (\paramsOk.
          if paramsOk then source_bind (source_iotaCertsFull margs r env d (source_instantiateLevels (cv_lparams cvj) usj (cv_type cvj))) (\certsOk.
            if certsOk then source_iotaIndexOk r env d mI rP (rr_ctorParams rl)
              (source_instantiateLevels (cv_lparams cvj) usj (cv_type cvj)) margs (rule_drop rP (rule_take mI args))
            else INR F)
          else INR F)
        else INR F)
    else INR T`;;
let SOURCE_FIND_REC_RULE = new_recursive_definition list_RECURSION
 `(!c. source_findRecRule [] c = NONE) /\
  (!rl rules c. source_findRecRule (CONS rl rules) c = if rr_ctor rl = c then SOME rl else source_findRecRule rules c)`;;
let SOURCE_IOTA_PREPARED = new_definition
 `source_iotaPrepared mode r env d cv mI rP rules us args major = match getAppFn major with
    EConst cj usj -> (match Env_find env cj with
      SOME (CICtor cvj np nf) -> (match source_findRecRule rules cj with
        SOME rl -> let margs = getAppArgs major in
          if LENGTH margs = rr_ctorParams rl + rr_nfields rl then
            source_bind (source_fireCheck mode r env d cv mI rP rl cvj us usj args margs) (\ok.
              if ok then INR (SOME (mkAppN (source_instantiateLevels (cv_lparams cv) us (rr_rhs rl))
                (APPEND (rule_take rP args) (rule_drop (rr_ctorParams rl) margs)))) else INR NONE)
          else INR NONE
        | NONE -> INR NONE)
      | _ -> INR NONE)
    | _ -> INR NONE`;;
let SOURCE_IOTA_REC = new_definition
 `source_iotaRec mode r prepare env d e = match getAppFn e with
    EConst c us -> (match Env_find env c with
      SOME (CIRec cv mI rP rules) -> let args = getAppArgs e in
        if LENGTH args = mI+1 /\ LENGTH us = LENGTH (cv_lparams cv) /\ ~(source_peelPis (mI+1) (cv_type cv) = NONE) then
          source_bind (prepare env d c rules (source_nth mI args))
            (\major. source_iotaPrepared mode r env d cv mI rP rules us args major)
        else INR NONE
      | _ -> INR NONE)
    | _ -> INR NONE`;;
let SOURCE_FIRE_CHECK_UNCONDITIONAL = prove
 (`!mode r env d cv mI rP rl cvj us usj args margs.
    ~(source_verifiedChecks mode) \/
    ~(source_iotaCase3 env rl cvj (FST (source_recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP))) ==>
    source_fireCheck mode r env d cv mI rP rl cvj us usj args margs = INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIRE_CHECK; LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;
let SOURCE_REC_FIRE_LEVELS = prove
 (`!rl lps us ctorLps args rP. FST (source_recFireComparands rl lps us ctorLps args rP) =
    FST (source_recFireComparands rl lps us ctorLps [] rP)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS] THEN
  STRUCT_CASES_TAC(ISPEC `rr_fire rl` (cases "rec_fire")) THEN REWRITE_TAC[FST]);;
let SOURCE_IOTA_CERTS_CONS_SUCCESS = prove
 (`!a args r env d ty. source_iotaCertsFull (CONS a args) r env d ty = INR T ==>
    ?A B ta. ty = EForall A B /\ source_call_infer r env d a = INR ta /\ source_call_defeq r env d ta A = INR T /\
      source_iotaCertsFull args r env d (source_inst1 a 0 B) = INR T`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_IOTA_CERTS_FULL; SOURCE_BIND_SUCCESS; SOURCE_IF_FALSE_SPEC; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_IOTA_INDEX_NO_INDICES = prove
 (`!r env d rP cnP ty margs idx. source_iotaIndexOk r env d rP rP cnP ty margs idx = INR T`,
  REWRITE_TAC[SOURCE_IOTA_INDEX_OK]);;
let SOURCE_IOTA_CASE3_LEVELS_REQUIRED = prove
 (`!mode r env d cv mI rP rl cvj us usj args margs.
    source_verifiedChecks mode /\ source_iotaCase3 env rl cvj
      (FST (source_recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP)) /\
    source_fireCheck mode r env d cv mI rP rl cvj us usj args margs = INR T ==>
    uc_equivList usj (FST (source_recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP)) = SOME T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIRE_CHECK; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[]) THEN ASM_REWRITE_TAC[SOURCE_BOOL_BIND_SUCCESS; SOURCE_LIFT_FUELED_TRUE] THEN MESON_TAC[]);;
let SOURCE_IDENTITY_PREPARE = new_definition
 `source_identityPrepare (env:kenv) (d:num) (c:kname) (rules:rec_rule list) e = (INR e:source_error+kexpr)`;;
let SOURCE_CERTIFIED_SPINE = new_recursive_definition list_RECURSION
 `(!r env d ty. source_certifiedSpine [] r env d ty <=> T) /\
  (!a args r env d ty. source_certifiedSpine (CONS a args) r env d ty <=>
    ?A B ta. ty = EForall A B /\ source_call_infer r env d a = INR ta /\ source_call_defeq r env d ta A = INR T /\
      source_certifiedSpine args r env d (source_inst1 a 0 B))`;;
let SOURCE_IOTA_CERTS_FULL_SUCCESS = prove
 (`!args r env d ty. source_iotaCertsFull args r env d ty = INR T <=> source_certifiedSpine args r env d ty`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_IOTA_CERTS_FULL; SOURCE_CERTIFIED_SPINE]; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr` (cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_IOTA_CERTS_FULL; SOURCE_CERTIFIED_SPINE; SOURCE_BIND_SUCCESS; SOURCE_IF_FALSE_SPEC;
    injectivity "sum"; injectivity "kexpr"; distinctness "kexpr"] THEN ASM_MESON_TAC[]);;
let SOURCE_FIRE_CHECK_CASE3_SUCCESS = prove
 (`!mode r env d cv mI rP rl cvj us usj args margs cmp.
    cmp = source_recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP /\
    source_verifiedChecks mode /\ source_iotaCase3 env rl cvj (FST cmp) /\
    source_fireCheck mode r env d cv mI rP rl cvj us usj args margs = INR T ==>
    uc_equivList usj (FST cmp) = SOME T /\
    source_defEqList r env d (rule_take (rr_ctorParams rl) margs) (SND cmp) = INR T /\
    source_iotaCertsFull margs r env d (source_instantiateLevels (cv_lparams cvj) usj (cv_type cvj)) = INR T /\
    source_iotaIndexOk r env d mI rP (rr_ctorParams rl)
      (source_instantiateLevels (cv_lparams cvj) usj (cv_type cvj)) margs (rule_drop rP (rule_take mI args)) = INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `cmp = source_recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `source_fireCheck mode r env d cv mI rP rl cvj us usj args margs = INR T` THEN
  REWRITE_TAC[SOURCE_FIRE_CHECK; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[SOURCE_BOOL_BIND_SUCCESS; SOURCE_LIFT_FUELED_TRUE]);;
let SOURCE_FIRE_CHECK_UNKNOWN_EXHAUSTS = prove
 (`!mode r env d cv mI rP rl cvj us usj args margs cmp.
    cmp = source_recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP /\
    source_verifiedChecks mode /\ source_iotaCase3 env rl cvj (FST cmp) /\ uc_equivList usj (FST cmp) = NONE ==>
    source_fireCheck mode r env d cv mI rP rl cvj us usj args margs = source_fail SourceExhausted SourceUniverseMismatch`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `cmp = source_recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP` THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FIRE_CHECK; LET_DEF; LET_END_DEF; SOURCE_LIFT_FUELED; SOURCE_FAIL; SOURCE_BIND_INL]);;
let source_iota_theorems = [
 "SOURCE_FIRE_CHECK_UNCONDITIONAL",SOURCE_FIRE_CHECK_UNCONDITIONAL;
 "SOURCE_REC_FIRE_LEVELS",SOURCE_REC_FIRE_LEVELS;
 "SOURCE_IOTA_CERTS_CONS_SUCCESS",SOURCE_IOTA_CERTS_CONS_SUCCESS;
 "SOURCE_IOTA_INDEX_NO_INDICES",SOURCE_IOTA_INDEX_NO_INDICES;
 "SOURCE_IOTA_CASE3_LEVELS_REQUIRED",SOURCE_IOTA_CASE3_LEVELS_REQUIRED;
 "SOURCE_IOTA_CERTS_FULL_SUCCESS",SOURCE_IOTA_CERTS_FULL_SUCCESS;
 "SOURCE_FIRE_CHECK_CASE3_SUCCESS",SOURCE_FIRE_CHECK_CASE3_SUCCESS;
 "SOURCE_FIRE_CHECK_UNKNOWN_EXHAUSTS",SOURCE_FIRE_CHECK_UNKNOWN_EXHAUSTS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE IOTA VERIFIED] %s\n%!" name) source_iota_theorems;;
