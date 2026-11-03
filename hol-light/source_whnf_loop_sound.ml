(* Semantic composition of the actual outer weak-head loop. Native capability
   is explicit here and must be derived from the installed operation contracts. *)
open Con_leche;;
open Source_claims;;
open Source_lambda;;
open Source_inference;;
open Source_delta;;
open Source_whnf_loop;;
let SOURCE_WHNF_STEP_SOUND = prove
 (`!S cval r env phi d k e out.
    (!a b. source_call_whnfcore r F env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_reduceNat r env d a = INR (SOME b) ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_unfoldDefinition env a = SOME b ==> source_redClaim S cval env phi d a b) /\
    (!a b. k a = INR b ==> source_redClaim S cval env phi d a b) /\
    source_whnfStep r env d k e = INR out ==> source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_STEP; SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `x:kexpr` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `x':kexpr option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `mid:kexpr` SUBST_ALL_TAC)) THENL
   [MP_TAC(ISPEC `source_unfoldDefinition env x` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (fun hn -> RULE_ASSUM_TAC(REWRITE_RULE[hn]) THEN ASSUME_TAC hn)
      (X_CHOOSE_THEN `mid:kexpr` (fun hd -> RULE_ASSUM_TAC(REWRITE_RULE[hd]) THEN ASSUME_TAC hd))) THENL
     [ASM_MESON_TAC[SOURCE_RED_REFL; injectivity "sum"];
      MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `mid:kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[]];
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `mid:kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[]]);;
let SOURCE_WHNF_LOOP_SOUND = prove
 (`!n S cval r env phi d e out.
    (!a b. source_call_whnfcore r F env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_reduceNat r env d a = INR (SOME b) ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_unfoldDefinition env a = SOME b ==> source_redClaim S cval env phi d a b) /\
    source_whnfLoop r env d n e = INR out ==> source_redClaim S cval env phi d e out`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_LOOP; SOURCE_FAIL; distinctness "sum"] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_WHNF_STEP_SOUND THEN
  MAP_EVERY EXISTS_TAC [`r:source_calls`; `source_whnfLoop r env d n`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_WHNF_BODY_SOUND = prove
 (`!S cval r env phi d e out. GradedEnvModel S env cval /\
    (!c cv value hint. Env_find env c = SOME (CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    (!a b. source_call_whnfcore r F env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_reduceNat r env d a = INR (SOME b) ==> source_redClaim S cval env phi d a b) /\
    source_whnfBody r env d e = INR out ==> source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_BODY] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_WHNF_LOOP_SOUND THEN MAP_EVERY EXISTS_TAC [`source_whnfLoopFuel`; `r:source_calls`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_UNFOLD_DEFINITION_SOUND]);;
let source_whnf_loop_sound_theorems = [
 "SOURCE_WHNF_STEP_SOUND",SOURCE_WHNF_STEP_SOUND;
 "SOURCE_WHNF_LOOP_SOUND",SOURCE_WHNF_LOOP_SOUND;
 "SOURCE_WHNF_BODY_SOUND",SOURCE_WHNF_BODY_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE WHNF LOOP SOUND VERIFIED] %s\n%!" name) source_whnf_loop_sound_theorems;;
