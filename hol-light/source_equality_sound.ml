(* Actual equality execution: delta, projection loops, and all continuation
   proofs compose from recursive calls and the remaining primitive services. *)
open Con_leche;;
open Source_claims;;
open Source_quick;;
open Source_delta;;
open Source_defeq_body;;
open Source_delta_sound;;
open Source_lazy_step_sound;;
open Source_lazy_loop_sound;;
open Source_lazy_projection_sound;;
open Source_compare_sound;;
let SOURCE_DELTA_DISPATCH_SOUND = prove
 (`!S cval mode r env phi d a b step.
    (!x y. source_unfoldDefinition env x=SOME y ==> source_redClaim S cval env phi d x y) /\
    (!cheap x y. source_call_whnfcore r cheap env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_quickDefEq mode r env d x y=INR (SOME T) ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_defeqSpine r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_lazyDeltaStep mode r env d a b=INR step ==> source_deltaStepSem S cval env phi d a b step`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y st. source_deltaQuick mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_DELTA_QUICK_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y st. source_deltaLeft mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_DELTA_LEFT_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y st. source_deltaRight mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_DELTA_RIGHT_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y st. source_deltaBoth mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_DELTA_BOTH_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LAZY_DELTA_STEP_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]);;
let SOURCE_EQUALITY_BODY_SOUND = prove
 (`!S cval mode r env phi d a b.
    SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
    (!c cv value hint. Env_find env c=SOME (CIDefn cv value hint) ==> source_closedWithParams (cv_lparams cv) value) /\
    (!d e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!d x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!cheap d x y. source_call_whnfcore r cheap env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!d x y. source_call_whnf r env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!d x y. source_defeqOffset r env d x y=INR (SOME T) ==> source_defeqClaim S cval env phi d x y) /\
    (!d x y. source_reduceNat r env d x=INR (SOME y) ==> source_redClaim S cval env phi d x y) /\
    (!d sn i x y. source_reduceProjCore mode r env d sn i x=INR (SOME y) ==> source_redClaim S cval env phi d (EProj sn i x) y) /\
    (!d x y. source_propIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!d x y. source_defeqStuck mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_defeqBody mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y. source_quickDefEq mode r env d x y=INR (SOME T) ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_QUICK_SOUND THEN
    MAP_EVERY EXISTS_TAC [`r:source_calls`;`mode:source_mode`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. source_defeqSpine r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_SPINE_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y st. source_lazyDeltaStep mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_DELTA_DISPATCH_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_UNFOLD_DEFINITION_SOUND]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y res. source_lazyDeltaReduction mode r env d source_defeqLoopFuel x y=INR res ==>
    source_lazyResultSem S cval env phi d x y res` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_LAZY_LOOP_SOUND THEN
    MAP_EVERY EXISTS_TAC [`source_defeqLoopFuel`;`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. source_defeqProjPair mode r env d x y=INR T ==> source_defeqClaim S cval env phi d x y` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_PROJ_PAIR_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_COMPARE_ASSEMBLED_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]);;
let source_equality_sound_theorems = [
 "SOURCE_DELTA_DISPATCH_SOUND",SOURCE_DELTA_DISPATCH_SOUND;
 "SOURCE_EQUALITY_BODY_SOUND",SOURCE_EQUALITY_BODY_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE EQUALITY SOUND VERIFIED] %s\n%!" name) source_equality_sound_theorems;;
