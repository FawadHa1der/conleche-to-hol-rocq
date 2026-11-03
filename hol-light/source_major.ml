(* Pinned source major preparation: raw K/eta/And rescue before whnf.
   Recursive calls are the actual source_calls interface. Rescue semantics
   are proved separately from these operational definitions. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_proof_irrel;;
open Source_literal_ops;;
open Source_iota;;
let SOURCE_AND_NAME = new_definition `source_andName = NStr NAnon [65;110;100]`;;
let SOURCE_RESERVED_BASIS_NAMES = new_definition
 `source_reservedBasisNames = [eqName;eqReflName;eqRecName;natName;natZeroName;natSuccName;natRecName;
   emptyName;emptyRecName;falseName;falseRecName;
   quotName;quotMkName;quotLiftName;quotIndName;quotSoundName]`;;
let SOURCE_SCOPE_ALLOWED = new_definition
 `source_scopeAllowed d fab major <=> source_wscoped d fab /\ source_bvarBound fab = 0 /\
    ALL (\l. MEM l (source_fvarLeaves major)) (source_fvarLeaves fab)`;;
let SOURCE_IS_CTOR_APP = new_definition
 `source_isCtorApp env e <=> match getAppFn e with EConst c us ->
    (match Env_find env c with SOME (CICtor cv np nf) -> T | _ -> F) | _ -> F`;;
let SOURCE_INDICES = new_recursive_definition num_RECURSION
 `source_indices 0 = [] /\ (!n. source_indices (SUC n) = APPEND (source_indices n) [n])`;;
let SOURCE_TOWER_SLOTS_ALL = new_definition
 `source_towerSlotsAll env tn nf <=> ALL (\j. ~(Env_findProj env tn j = NONE)) (source_indices nf)`;;
let SOURCE_ETA_FAB_ARGS = new_definition
 `source_etaFabArgs tn targs major nf = APPEND targs (MAP (\j. EProj tn j major) (source_indices nf))`;;
let SOURCE_AND_RESCUE_SLOTS = new_definition
 `source_andRescueSlots env ctor np us <=> ALL (\j. match Env_findProj env source_andName j with
    SOME entry -> source_pe_ctor entry = ctor /\ source_pe_numparams entry = np /\
      source_pe_numfields entry = 2 /\ source_entryFireOk entry us | NONE -> F) (source_indices 2)`;;
let SOURCE_CHECKED_FABRICATION = new_definition
 `source_checkedFabrication mode r env d tmaj major fab = if source_scopeAllowed d fab major then
    source_bind (source_call_inferio r env d fab) (\tfab.
      source_bind (source_call_defeq r env d tmaj tfab) (\eq.
        if eq then source_bind (if source_verifiedChecks mode then source_proofIrrel r env d fab major else INR T)
          (\ok. if ok then INR fab else INR major) else INR major)) else INR major`;;
let SOURCE_MAJOR_TO_CTOR = new_definition
 `source_majorToCtor mode r env d (recName:kname) rules major = if source_isCtorApp env major then INR major else
    match rules with [rl] -> (match Env_find env (rr_ctor rl) with
      SOME (CICtor cvj cnP cnF) -> (match getAppFn (source_piResult (cv_type cvj)) with
        EConst tn tus -> (match Env_find env tn with
          SOME (CIIndAll cvT caps) ->
            if rr_k rl then source_bind (source_call_inferio r env d major) (\tm.
              source_bind (source_call_whnf r env d tm) (\tmaj. match getAppFn tmaj with
                EConst tn' us -> if tn' = tn /\ LENGTH (cv_lparams cvj) = LENGTH us then
                  if cnP <= LENGTH (getAppArgs tmaj) then source_checkedFabrication mode r env d tmaj major
                    (mkAppN (EConst (rr_ctor rl) us) (rule_take cnP (getAppArgs tmaj))) else INR major
                  else INR major | _ -> INR major))
            else if rr_eta rl then source_bind (source_call_inferio r env d major) (\tm.
              source_bind (source_call_whnf r env d tm) (\tmaj. match getAppFn tmaj with
                EConst tn' us -> if tn' = tn /\ LENGTH (getAppArgs tmaj) = caps_etaParams caps /\
                  LENGTH us = LENGTH (cv_lparams cvT) /\ source_capsNeverZero (cv_lparams cvT) us caps /\
                  ~(MEM tn source_reservedBasisNames) /\ ~(MEM (caps_etaCtor caps) source_reservedBasisNames) /\
                  source_towerSlotsAll env tn (caps_etaFields caps) then
                    let fab = mkAppN (EConst (caps_etaCtor caps) us)
                      (source_etaFabArgs tn (getAppArgs tmaj) major (caps_etaFields caps)) in
                    if source_scopeAllowed d fab major then INR fab else INR major
                  else INR major | _ -> INR major))
            else if tn = source_andName then source_bind (source_call_inferio r env d major) (\tm.
              source_bind (source_call_whnf r env d tm) (\tmaj. match getAppFn tmaj with
                EConst tn' us -> if tn' = tn /\ LENGTH (getAppArgs tmaj) = cnP /\
                  LENGTH (cv_lparams cvj) = LENGTH us /\ source_andRescueSlots env (rr_ctor rl) cnP us then
                  source_checkedFabrication mode r env d tmaj major
                    (mkAppN (EConst (rr_ctor rl) us) (APPEND (getAppArgs tmaj) [EProj tn 0 major; EProj tn 1 major]))
                  else INR major | _ -> INR major))
            else INR major
          | _ -> INR major) | _ -> INR major) | _ -> INR major) | _ -> INR major`;;
let SOURCE_PREPARE_MAJOR = new_definition
 `source_prepareMajor mode r env d recName rules major = if source_recRuleK rules then
    source_bind (source_majorToCtor mode r env d recName rules major) (\majorK.
      if source_isCtorApp env majorK then source_litMajorToCtor r env d majorK else INR majorK)
    else source_bind (if source_isStrLit major then INR major else source_majorToCtor mode r env d recName rules major) (\majorE.
      if source_isCtorApp env majorE then INR majorE else
        source_bind (source_call_whnf r env d majorE) (\major0.
          source_bind (source_litMajorToCtor r env d major0) (\major1.
            source_majorToCtor mode r env d recName rules major1)))`;;
let SOURCE_RUN_IOTA = new_definition
 `source_runIota mode r env d e = source_iotaRec mode r (source_prepareMajor mode r) env d e`;;
let SOURCE_MAJOR_CTOR = prove
 (`!mode r env d c rules e. source_isCtorApp env e ==> source_majorToCtor mode r env d c rules e = INR e`,
  SIMP_TAC[SOURCE_MAJOR_TO_CTOR]);;
let SOURCE_CTOR_NOT_LITERAL = prove
 (`!env l. ~source_isCtorApp env (ELit l)`, REWRITE_TAC[SOURCE_IS_CTOR_APP; getAppFn]);;
let SOURCE_CTOR_NOT_STR = prove
 (`!e env. source_isCtorApp env e ==> ~source_isStrLit e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_IS_STR_LIT] THEN MESON_TAC[SOURCE_CTOR_NOT_LITERAL]);;
let SOURCE_CTOR_LITERAL_ID = prove
 (`!e r env d. source_isCtorApp env e ==> source_litMajorToCtor r env d e = INR e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LIT_MAJOR_TO_CTOR] THEN MESON_TAC[SOURCE_CTOR_NOT_LITERAL]);;
let SOURCE_PREPARE_CTOR = prove
 (`!mode r env d c rules e. source_isCtorApp env e ==> source_prepareMajor mode r env d c rules e = INR e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PREPARE_MAJOR] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_MAJOR_CTOR; SOURCE_CTOR_NOT_STR; COND_ID; SOURCE_BIND_INR; SOURCE_CTOR_LITERAL_ID]);;
let SOURCE_FAILED_K_STAYS = prove
 (`!mode r env d c rules e. source_recRuleK rules /\ source_majorToCtor mode r env d c rules e = INR e /\
    ~source_isCtorApp env e ==> source_prepareMajor mode r env d c rules e = INR e`,
  SIMP_TAC[SOURCE_PREPARE_MAJOR; SOURCE_BIND_INR]);;
let SOURCE_PREPARE_RESCUE_FIRST = prove
 (`!mode r env d c rules e e'. ~source_recRuleK rules /\ ~source_isStrLit e /\
    source_majorToCtor mode r env d c rules e = INR e' /\ source_isCtorApp env e' ==>
    source_prepareMajor mode r env d c rules e = INR e'`,
  SIMP_TAC[SOURCE_PREPARE_MAJOR; SOURCE_BIND_INR]);;
let SOURCE_SCOPE_ALLOWED_FRAME = prove
 (`!d fab major. source_frame d major /\ source_scopeAllowed d fab major ==>
    source_frame d fab /\ source_leavesSub fab major`,
  REWRITE_TAC[SOURCE_FRAME; SOURCE_SCOPE_ALLOWED; SOURCE_LEAVES_SUB; GSYM ALL_MEM; SOURCE_LEAVES_BOUNDED] THEN MESON_TAC[]);;
let source_major_theorems = [
 "SOURCE_MAJOR_CTOR",SOURCE_MAJOR_CTOR; "SOURCE_CTOR_NOT_LITERAL",SOURCE_CTOR_NOT_LITERAL;
 "SOURCE_CTOR_NOT_STR",SOURCE_CTOR_NOT_STR; "SOURCE_CTOR_LITERAL_ID",SOURCE_CTOR_LITERAL_ID;
 "SOURCE_PREPARE_CTOR",SOURCE_PREPARE_CTOR; "SOURCE_FAILED_K_STAYS",SOURCE_FAILED_K_STAYS;
 "SOURCE_PREPARE_RESCUE_FIRST",SOURCE_PREPARE_RESCUE_FIRST; "SOURCE_SCOPE_ALLOWED_FRAME",SOURCE_SCOPE_ALLOWED_FRAME];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE MAJOR VERIFIED] %s\n%!" name) source_major_theorems;;
