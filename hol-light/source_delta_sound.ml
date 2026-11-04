(* Semantic result relations for the exact lazy-delta state machine. Negative
   and unknown verdicts do not assert equality. *)
open Con_leche;;
open Source_claims;;
open Source_defeq;;
open Source_lambda;;
open Source_defeq_body;;
let SOURCE_DELTA_STEP_SEM = new_definition
 `source_deltaStepSem S cval env phi d a b step <=> match step with
    SourceDeltaCont a' b' -> source_redClaim S cval env phi d a a' /\ source_redClaim S cval env phi d b b'
    | SourceDeltaEq -> source_defeqClaim S cval env phi d a b
    | SourceDeltaDiff -> T | SourceDeltaUnknown -> T`;;
let SOURCE_LAZY_RESULT_SEM = new_definition
 `source_lazyResultSem S cval env phi d a b res <=> match res with
    SourceLazyVerdict ok -> (ok ==> source_defeqClaim S cval env phi d a b)
    | SourceLazyStuck a' b' -> source_redClaim S cval env phi d a a' /\ source_redClaim S cval env phi d b b'`;;
let SOURCE_DELTA_STEP_REDL = prove
 (`!step S cval env phi d a a' b. source_redClaim S cval env phi d a a' /\ source_deltaStepSem S cval env phi d a' b step ==>
    source_deltaStepSem S cval env phi d a b step`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `step:source_delta_step` (cases "source_delta_step")) THEN
  REWRITE_TAC[SOURCE_DELTA_STEP_SEM] THEN MESON_TAC[SOURCE_RED_TRANS; SOURCE_DEFEQ_REDL]);;
let SOURCE_DELTA_STEP_REDR = prove
 (`!step S cval env phi d a b b'. source_redClaim S cval env phi d b b' /\ source_deltaStepSem S cval env phi d a b' step ==>
    source_deltaStepSem S cval env phi d a b step`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `step:source_delta_step` (cases "source_delta_step")) THEN
  REWRITE_TAC[SOURCE_DELTA_STEP_SEM] THEN MESON_TAC[SOURCE_RED_TRANS; SOURCE_DEFEQ_REDR]);;
let SOURCE_LAZY_RESULT_REDL = prove
 (`!res S cval env phi d a a' b. source_redClaim S cval env phi d a a' /\ source_lazyResultSem S cval env phi d a' b res ==>
    source_lazyResultSem S cval env phi d a b res`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `res:source_lazy_result` (cases "source_lazy_result")) THEN
  REWRITE_TAC[SOURCE_LAZY_RESULT_SEM] THEN MESON_TAC[SOURCE_RED_TRANS; SOURCE_DEFEQ_REDL]);;
let SOURCE_LAZY_RESULT_REDR = prove
 (`!res S cval env phi d a b b'. source_redClaim S cval env phi d b b' /\ source_lazyResultSem S cval env phi d a b' res ==>
    source_lazyResultSem S cval env phi d a b res`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `res:source_lazy_result` (cases "source_lazy_result")) THEN
  REWRITE_TAC[SOURCE_LAZY_RESULT_SEM] THEN MESON_TAC[SOURCE_RED_TRANS; SOURCE_DEFEQ_REDR]);;
let SOURCE_DELTA_QUICK_SOUND = prove
 (`!S cval mode r env phi d a b step.
    (!x y. source_quickDefEq mode r env d x y=INR (SOME T) ==> source_defeqClaim S cval env phi d x y) /\
    source_deltaQuick mode r env d a b=INR step ==> source_deltaStepSem S cval env phi d a b step`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DELTA_QUICK; SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `x:bool option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `v:bool` SUBST_ALL_TAC)) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"]) THEN
    SUBGOAL_THEN `step=SourceDeltaCont a b` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[SOURCE_DELTA_STEP_SEM; SOURCE_RED_REFL]];
    DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `v:bool` BOOL_CASES_AX) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"]) THENL
     [SUBGOAL_THEN `step=SourceDeltaEq` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; REWRITE_TAC[SOURCE_DELTA_STEP_SEM] THEN ASM_MESON_TAC[]];
      SUBGOAL_THEN `step=SourceDeltaDiff` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; REWRITE_TAC[SOURCE_DELTA_STEP_SEM]]]]);;
let SOURCE_DELTA_LEFT_SOUND = prove
 (`!S cval mode r env phi d a b step.
    (!x y. source_unfoldDefinition env x=SOME y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_call_whnfcore r T env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y st. source_deltaQuick mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st) /\
    source_deltaLeft mode r env d a b=INR step ==> source_deltaStepSem S cval env phi d a b step`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DELTA_LEFT] THEN
  MP_TAC(ISPEC `source_unfoldDefinition env a` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `mid:kexpr` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"] THEN STRIP_TAC THENL
   [UNDISCH_TAC `SourceDeltaUnknown=step` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_DELTA_STEP_SEM];
    MATCH_MP_TAC SOURCE_DELTA_STEP_REDL THEN EXISTS_TAC `x:kexpr` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `mid:kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]]);;
let SOURCE_DELTA_RIGHT_SOUND = prove
 (`!S cval mode r env phi d a b step.
    (!x y. source_unfoldDefinition env x=SOME y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_call_whnfcore r T env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y st. source_deltaQuick mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st) /\
    source_deltaRight mode r env d a b=INR step ==> source_deltaStepSem S cval env phi d a b step`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DELTA_RIGHT] THEN
  MP_TAC(ISPEC `source_unfoldDefinition env b` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `mid:kexpr` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"] THEN STRIP_TAC THENL
   [UNDISCH_TAC `SourceDeltaUnknown=step` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_DELTA_STEP_SEM];
    MATCH_MP_TAC SOURCE_DELTA_STEP_REDR THEN EXISTS_TAC `x:kexpr` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `mid:kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]]);;
let SOURCE_DELTA_BOTH_SOUND = prove
 (`!S cval mode r env phi d a b step.
    (!x y. source_unfoldDefinition env x=SOME y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_call_whnfcore r T env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y st. source_deltaQuick mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st) /\
    source_deltaBoth mode r env d a b=INR step ==> source_deltaStepSem S cval env phi d a b step`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DELTA_BOTH] THEN
  MP_TAC(ISPEC `source_unfoldDefinition env a` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `va:kexpr` ASSUME_TAC)) THEN
  MP_TAC(ISPEC `source_unfoldDefinition env b` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `vb:kexpr` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"] THEN STRIP_TAC THEN
  TRY(UNDISCH_TAC `SourceDeltaUnknown=step` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_DELTA_STEP_SEM] THEN NO_TAC) THEN
  MATCH_MP_TAC SOURCE_DELTA_STEP_REDL THEN EXISTS_TAC `x:kexpr` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `va:kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_DELTA_STEP_REDR THEN EXISTS_TAC `x':kexpr` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `vb:kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]]);;
let source_delta_sound_theorems = [
 "SOURCE_DELTA_STEP_REDL",SOURCE_DELTA_STEP_REDL;
 "SOURCE_DELTA_STEP_REDR",SOURCE_DELTA_STEP_REDR;
 "SOURCE_LAZY_RESULT_REDL",SOURCE_LAZY_RESULT_REDL;
 "SOURCE_LAZY_RESULT_REDR",SOURCE_LAZY_RESULT_REDR;
 "SOURCE_DELTA_QUICK_SOUND",SOURCE_DELTA_QUICK_SOUND;
 "SOURCE_DELTA_LEFT_SOUND",SOURCE_DELTA_LEFT_SOUND;
 "SOURCE_DELTA_RIGHT_SOUND",SOURCE_DELTA_RIGHT_SOUND;
 "SOURCE_DELTA_BOTH_SOUND",SOURCE_DELTA_BOTH_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE DELTA SOUND VERIFIED] %s\n%!" name) source_delta_sound_theorems;;
