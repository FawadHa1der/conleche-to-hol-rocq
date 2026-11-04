(* The complete equality body now consumes the checked stuck-head dispatcher.
   Fast proof, structure, native arithmetic and projection services
   remain visible premises pending their installed-environment invariants. *)
open Con_leche;;
open Source_claims;;
open Source_certificate_sound;;
open Source_stuck_sound;;
open Source_equality_sound;;
open Source_offset_sound;;
let SOURCE_EQUALITY_EXECUTION_SOUND = prove
 (`!S cval mode r env phi d a b.
    SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
    (!c cv value hint. Env_find env c=SOME (CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    (!d e ty. source_call_inferio r env d e=INR ty ==> source_ioClaim S cval env phi d e ty) /\
    (!d e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!d x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!cheap d x y. source_call_whnfcore r cheap env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!d x y. source_call_whnf r env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (natLit_wf env ==> source_natLitSupported env) /\
    (!d x y. source_reduceNat r env d x=INR (SOME y) ==> source_redClaim S cval env phi d x y) /\
    (!d sn i x y. source_reduceProjCore mode r env d sn i x=INR (SOME y) ==> source_redClaim S cval env phi d (EProj sn i x) y) /\
    (!d e. source_isProofFast env e ==> source_termPoint S cval env phi d e) /\
    (!d x y. source_proofIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!d x y. source_structEtaCert r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!d x y. source_structUnitCert r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_defeqBody mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d x y. source_defeqOffset r env d x y=INR (SOME T) ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_OFFSET_SOUND THEN
    EXISTS_TAC `r:source_calls` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d x y. source_propIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_PROP_CERTIFICATE_SOUND THEN
    EXISTS_TAC `r:source_calls` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d x y. source_stuckIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STUCK_CERTIFICATE_SOUND THEN
    EXISTS_TAC `r:source_calls` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d x y. source_defeqStuck mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STUCK_EXECUTION_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_EQUALITY_BODY_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]);;
let source_equality_execution_theorems = ["SOURCE_EQUALITY_EXECUTION_SOUND",SOURCE_EQUALITY_EXECUTION_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE EQUALITY EXECUTION VERIFIED] %s\n%!" name) source_equality_execution_theorems;;
