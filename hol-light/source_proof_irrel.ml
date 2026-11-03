(* Exact infer-only proof-irrelevance test; the recursive point theorem remains
   a separate obligation of the actual mutually recursive checker. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_claims;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_prop_point;;
let SOURCE_PROOF_IRREL = new_definition
 `source_proofIrrel r env d a b = source_bind (source_call_inferio r env d a) (\ta.
    source_bind (source_call_inferio r env d ta) (\tta.
      source_bind (source_call_whnf r env d tta) (\sa. match sa with
        ESort u -> source_bind (source_liftFueled SourceUniverseMismatch (uc_equiv u LZero)) (\okA.
          source_bind (source_call_inferio r env d b) (\tb.
            source_bind (source_call_inferio r env d tb) (\ttb.
              source_bind (source_call_whnf r env d ttb) (\sb. match sb with
                ESort v -> source_bind (source_liftFueled SourceUniverseMismatch (uc_equiv v LZero)) (\okB. INR (okA /\ okB))
                | _ -> INR F))))
        | _ -> INR F)))`;;
let SOURCE_BOOL_AND_BIND = prove
 (`!p:source_error+bool. !b. source_bind p (\ok. INR (b /\ ok)) = INR T <=> b /\ p = INR T`,
  REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_PROOF_IRREL_RIGHT = new_definition
 `source_proofIrrelRight r env d b okA = source_bind (source_call_inferio r env d b) (\tb.
    source_bind (source_call_inferio r env d tb) (\ttb.
      source_bind (source_call_whnf r env d ttb) (\sb. match sb with
        ESort v -> source_bind (source_liftFueled SourceUniverseMismatch (uc_equiv v LZero)) (\okB. INR (okA /\ okB))
        | _ -> INR F)))`;;
let SOURCE_PROOF_IRREL_RIGHT_SUCCESS = prove
 (`!r env d b okA. source_proofIrrelRight r env d b okA = INR T ==>
    okA /\ ?tb ttb v. source_call_inferio r env d b = INR tb /\ source_call_inferio r env d tb = INR ttb /\
      source_call_whnf r env d ttb = INR (ESort v) /\ uc_equiv v LZero = SOME T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROOF_IRREL_RIGHT; SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `tb:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ttb:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `sb:kexpr` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM MP_TAC THEN MP_TAC(ISPEC `sb:kexpr` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BOOL_AND_BIND; SOURCE_LIFT_FUELED_TRUE; injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_PROOF_IRREL_SPLIT = prove
 (`!r env d a b. source_proofIrrel r env d a b = source_bind (source_call_inferio r env d a) (\ta.
    source_bind (source_call_inferio r env d ta) (\tta.
      source_bind (source_call_whnf r env d tta) (\sa. match sa with
        ESort u -> source_bind (source_liftFueled SourceUniverseMismatch (uc_equiv u LZero)) (\okA. source_proofIrrelRight r env d b okA)
        | _ -> INR F)))`, REWRITE_TAC[SOURCE_PROOF_IRREL; SOURCE_PROOF_IRREL_RIGHT]);;
let SOURCE_PROOF_IRREL_SUCCESS = prove
 (`!r env d a b. source_proofIrrel r env d a b = INR T ==>
    ?ta tta u tb ttb v. source_call_inferio r env d a = INR ta /\ source_call_inferio r env d ta = INR tta /\
      source_call_whnf r env d tta = INR (ESort u) /\ uc_equiv u LZero = SOME T /\
      source_call_inferio r env d b = INR tb /\ source_call_inferio r env d tb = INR ttb /\
      source_call_whnf r env d ttb = INR (ESort v) /\ uc_equiv v LZero = SOME T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROOF_IRREL_SPLIT; SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `tta:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `sa:kexpr` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM MP_TAC THEN MP_TAC(ISPEC `sa:kexpr` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x /\ ?tb ttb v. source_call_inferio r env d b = INR tb /\ source_call_inferio r env d tb = INR ttb /\
    source_call_whnf r env d ttb = INR (ESort v) /\ uc_equiv v LZero = SOME T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROOF_IRREL_RIGHT_SUCCESS]; ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_LIFT_FUELED_TRUE]);;
let SOURCE_PROOF_IRREL_SOUND_FROM_POINT = prove
 (`!S cval r env phi d a b.
    (!d e ty. source_call_inferio r env d e = INR ty ==> source_ioClaim S cval env phi d e ty) /\
    (!d ty tt u. source_call_inferio r env d ty = INR tt /\ source_call_whnf r env d tt = INR (ESort u) /\
      Level_eval phi u = 0 ==> source_propPoint S cval env phi d ty) /\
    source_proofIrrel r env d a b = INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ta tta u tb ttb v. source_call_inferio r env d a = INR ta /\ source_call_inferio r env d ta = INR tta /\
      source_call_whnf r env d tta = INR (ESort u) /\ uc_equiv u LZero = SOME T /\
      source_call_inferio r env d b = INR tb /\ source_call_inferio r env d tb = INR ttb /\
      source_call_whnf r env d ttb = INR (ESort v) /\ uc_equiv v LZero = SOME T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROOF_IRREL_SUCCESS]; ALL_TAC] THEN
  SUBGOAL_THEN `Level_eval phi u = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[UC_EQUIV_SOUND; LEVEL_EVAL]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_PROP_PROOF_IRRELEVANCE THEN EXISTS_TAC `ta:kexpr` THEN ASM_MESON_TAC[]);;
let SOURCE_PROOF_IRREL_LEFT_FALSE_STILL_CHECKS_RIGHT = prove
 (`!r env d a b ta tta u err. source_call_inferio r env d a = INR ta /\ source_call_inferio r env d ta = INR tta /\
    source_call_whnf r env d tta = INR (ESort u) /\ uc_equiv u LZero = SOME F /\ source_call_inferio r env d b = INL err ==>
    source_proofIrrel r env d a b = INL err`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_PROOF_IRREL; SOURCE_BIND_INR; SOURCE_BIND_INL; SOURCE_LIFT_FUELED]);;
let SOURCE_PROOF_IRREL_LEFT_UNKNOWN_EXHAUSTS = prove
 (`!r env d a b ta tta u. source_call_inferio r env d a = INR ta /\ source_call_inferio r env d ta = INR tta /\
    source_call_whnf r env d tta = INR (ESort u) /\ uc_equiv u LZero = NONE ==>
    source_proofIrrel r env d a b = source_fail SourceExhausted SourceUniverseMismatch`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_PROOF_IRREL; SOURCE_BIND_INR; SOURCE_BIND_INL; SOURCE_LIFT_FUELED; SOURCE_FAIL]);;
let source_proof_irrel_theorems = [
 "SOURCE_BOOL_AND_BIND",SOURCE_BOOL_AND_BIND;
 "SOURCE_PROOF_IRREL_RIGHT_SUCCESS",SOURCE_PROOF_IRREL_RIGHT_SUCCESS;
 "SOURCE_PROOF_IRREL_SPLIT",SOURCE_PROOF_IRREL_SPLIT;
 "SOURCE_PROOF_IRREL_SUCCESS",SOURCE_PROOF_IRREL_SUCCESS;
 "SOURCE_PROOF_IRREL_SOUND_FROM_POINT",SOURCE_PROOF_IRREL_SOUND_FROM_POINT;
 "SOURCE_PROOF_IRREL_LEFT_FALSE_STILL_CHECKS_RIGHT",SOURCE_PROOF_IRREL_LEFT_FALSE_STILL_CHECKS_RIGHT;
 "SOURCE_PROOF_IRREL_LEFT_UNKNOWN_EXHAUSTS",SOURCE_PROOF_IRREL_LEFT_UNKNOWN_EXHAUSTS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROOF IRREL VERIFIED] %s\n%!" name) source_proof_irrel_theorems;;
