(* The six actual recursive slots share one semantic invariant. Environment
   and recursive capabilities are kept explicit so subsequent installation
   proofs must discharge them before yielding an end-to-end checker theorem. *)
open Con_leche;;
open Source_claims;;
open Source_knot;;
open Source_native_execution;;
open Source_equality_execution;;
open Source_fast_point;;
let SOURCE_CALLS_SOUND = new_definition
 `source_callsSound S cval env phi r <=>
   (!cheap d e out. source_call_whnfcore r cheap env d e=INR out ==> source_redClaim S cval env phi d e out) /\
   (!d e out. source_call_whnf r env d e=INR out ==> source_redClaim S cval env phi d e out) /\
   (!d e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
   (!d a b. source_call_defeq r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
   (!d a b. source_call_defeqe r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
   (!d e ty. source_call_inferio r env d e=INR ty ==> source_ioClaim S cval env phi d e ty)`;;
let SOURCE_ENV_SERVICES = new_definition
 `source_envServices S cval env phi <=> SetTheory S /\ GradedEnvModel S env cval /\
   (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci))) /\
   (!c cv value hint. Env_find env c=SOME (CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
   (natLit_wf env ==> source_natLitSupported env) /\
   source_nativeSignatures S cval env phi /\ source_nativeGroundValues S cval env /\
   (!d sn i sub ty ty' T. source_inferProjection env sn i sub ty'=INR T /\
     source_fullClaim S cval env phi d sub ty /\ source_redClaim S cval env phi d ty ty' ==>
     source_fullClaim S cval env phi d (EProj sn i sub) T) /\
   (!d sn i sub ty ty' T. source_inferProjection env sn i sub ty'=INR T /\
     source_ioClaim S cval env phi d sub ty /\ source_redClaim S cval env phi d ty ty' /\
     (!A B. ty=EForall A B ==> ty'=ty) ==>
     source_ioClaim S cval env phi d (EProj sn i sub) T)`;;
let SOURCE_RECURSIVE_SERVICES = new_definition
 `source_recursiveServices S cval env phi mode r <=>
   (!d e out. source_runIota mode r env d e=INR (SOME out) ==> source_redClaim S cval env phi d e out) /\
   (!d sn i e out. source_reduceProjCore mode r env d sn i e=INR (SOME out) ==>
     source_redClaim S cval env phi d (EProj sn i e) out) /\
   (!d a b. source_structEtaCert r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
   (!d a b. source_structUnitCert r env d a b=INR T ==> source_defeqClaim S cval env phi d a b)`;;
let SOURCE_SERVICES_FAST_POINT = prove
 (`!S cval env phi. source_envServices S cval env phi ==>
    !d e. source_isProofFast env e ==> source_termPoint S cval env phi d e`,
  REWRITE_TAC[SOURCE_ENV_SERVICES] THEN MESON_TAC[SOURCE_FAST_POINT]);;
let SOURCE_CALLS_SOUND_ZERO = prove
 (`!S cval env phi mode. source_callsSound S cval env phi (source_pureKnot mode 0)`,
  REWRITE_TAC[SOURCE_CALLS_SOUND; SOURCE_PURE_KNOT; SOURCE_CORE_KNOT; SOURCE_CALL_WHNFCORE; SOURCE_CALL_WHNF;
    SOURCE_CALL_INFER; SOURCE_CALL_DEFEQ; SOURCE_CALL_DEFEQE; SOURCE_CALL_INFERIO; SOURCE_FAIL; distinctness "sum"]);;
let SOURCE_SERVICES_NATIVE = prove
 (`!S cval env phi r d e out. source_envServices S cval env phi /\ source_callsSound S cval env phi r /\
    source_reduceNat r env d e=INR (SOME out) ==> source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ENV_SERVICES; SOURCE_CALLS_SOUND] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NATIVE_BODY_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_MESON_TAC[]);;
let SOURCE_SERVICES_EQUALITY = prove
 (`!S cval env phi mode r d a b. source_envServices S cval env phi /\ source_verifiedChecks mode /\
    source_callsSound S cval env phi r /\ source_recursiveServices S cval env phi mode r /\
    (!d x y. source_proofIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_defeqBody mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d e out. source_reduceNat r env d e=INR (SOME out) ==> source_redClaim S cval env phi d e out` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SERVICES_NATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `!d e. source_isProofFast env e ==> source_termPoint S cval env phi d e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SERVICES_FAST_POINT]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_ENV_SERVICES; SOURCE_CALLS_SOUND; SOURCE_RECURSIVE_SERVICES]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC SOURCE_EQUALITY_EXECUTION_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_EAGER_VERIFIED = prove
 (`!mode. source_verifiedChecks mode ==> source_verifiedChecks (source_toEager mode)`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `mode:source_mode` (cases "source_mode")) THEN REWRITE_TAC[SOURCE_VERIFIED_CHECKS; SOURCE_TO_EAGER]);;
let source_semantic_services_theorems = [
 "SOURCE_SERVICES_FAST_POINT",SOURCE_SERVICES_FAST_POINT;
 "SOURCE_CALLS_SOUND_ZERO",SOURCE_CALLS_SOUND_ZERO;
 "SOURCE_SERVICES_NATIVE",SOURCE_SERVICES_NATIVE;
 "SOURCE_SERVICES_EQUALITY",SOURCE_SERVICES_EQUALITY;
 "SOURCE_EAGER_VERIFIED",SOURCE_EAGER_VERIFIED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE SEMANTIC SERVICES VERIFIED] %s\n%!" name) source_semantic_services_theorems;;
