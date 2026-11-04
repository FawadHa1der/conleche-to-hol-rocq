(* Hint-directed delta dispatch and speculative projection unfolding preserve
   the pending comparison's semantic result relation. *)
open Con_leche;;
open Source_claims;;
open Source_defeq;;
open Source_lambda;;
open Source_defeq_body;;
open Source_delta_sound;;
let SOURCE_TRY_PROJ_SUCCESS = prove
 (`!r env d e out. source_tryUnfoldProjApp r env d e=INR (SOME out) ==>
    source_call_whnfcore r F env d e=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TRY_UNFOLD_PROJ_APP] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; injectivity "sum"; distinctness "option"] THEN
  STRIP_TAC THEN ASM_CASES_TAC `x:kexpr=e` THEN ASM_MESON_TAC[injectivity "option"; distinctness "option"]);;
let SOURCE_DELTA_PROJ_RIGHT_SOUND = prove
 (`!S cval mode r env phi d a b step.
    (!x y. source_call_whnfcore r F env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y st. source_deltaQuick mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st) /\
    (!st. source_deltaLeft mode r env d a b=INR st ==> source_deltaStepSem S cval env phi d a b st) /\
    source_bind (source_tryUnfoldProjApp r env d b) (\bp. match bp with
      SOME b2 -> source_deltaQuick mode r env d a b2 | NONE -> source_deltaLeft mode r env d a b)=INR step ==>
    source_deltaStepSem S cval env phi d a b step`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `x:kexpr option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `mid:kexpr` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DELTA_STEP_REDR THEN EXISTS_TAC `mid:kexpr` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_TRY_PROJ_SUCCESS]; ASM_MESON_TAC[]]);;
let SOURCE_DELTA_PROJ_LEFT_SOUND = prove
 (`!S cval mode r env phi d a b step.
    (!x y. source_call_whnfcore r F env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y st. source_deltaQuick mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st) /\
    (!st. source_deltaRight mode r env d a b=INR st ==> source_deltaStepSem S cval env phi d a b st) /\
    source_bind (source_tryUnfoldProjApp r env d a) (\ap. match ap with
      SOME a2 -> source_deltaQuick mode r env d a2 b | NONE -> source_deltaRight mode r env d a b)=INR step ==>
    source_deltaStepSem S cval env phi d a b step`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `x:kexpr option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `mid:kexpr` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DELTA_STEP_REDL THEN EXISTS_TAC `mid:kexpr` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_TRY_PROJ_SUCCESS]; ASM_MESON_TAC[]]);;
let SOURCE_DELTA_SAME_SOUND = prove
 (`!S cval mode r env phi d a b step test.
    (source_defeqSpine r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
    (!st. source_deltaBoth mode r env d a b=INR st ==> source_deltaStepSem S cval env phi d a b st) /\
    source_bind (if test then source_defeqSpine r env d a b else INR F)
      (\same. if same then INR SourceDeltaEq else source_deltaBoth mode r env d a b)=INR step ==>
    source_deltaStepSem S cval env phi d a b step`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `x:bool` BOOL_CASES_AX) THEN RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"]) THENL
   [SUBGOAL_THEN `step=SourceDeltaEq` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[SOURCE_DELTA_STEP_SEM] THEN DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `test:bool` BOOL_CASES_AX) THEN RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"]) THEN ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;
let SOURCE_LAZY_DELTA_STEP_SOUND = prove
 (`!S cval mode r env phi d a b step.
    (!x y. source_call_whnfcore r F env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y st. source_deltaQuick mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st) /\
    (!x y st. source_deltaLeft mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st) /\
    (!x y st. source_deltaRight mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st) /\
    (!x y st. source_deltaBoth mode r env d x y=INR st ==> source_deltaStepSem S cval env phi d x y st) /\
    (!x y. source_defeqSpine r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_lazyDeltaStep mode r env d a b=INR step ==> source_deltaStepSem S cval env phi d a b step`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `source_unfoldableHead env a` THEN ASM_CASES_TAC `source_unfoldableHead env b` THENL
   [UNDISCH_TAC `source_lazyDeltaStep mode r env d a b=INR step` THEN
    ASM_REWRITE_TAC[SOURCE_LAZY_DELTA_STEP; LET_DEF; LET_END_DEF] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_DELTA_SAME_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`; `r:source_calls`;
      `source_sameRegular (source_headHint env a) (source_headHint env b) /\ source_sameConstHeads a b`] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `source_bind (source_tryUnfoldProjApp r env d b) (\bp. match bp with
      SOME b2 -> source_deltaQuick mode r env d a b2 | NONE -> source_deltaLeft mode r env d a b)=INR step` ASSUME_TAC THENL
     [UNDISCH_TAC `source_lazyDeltaStep mode r env d a b=INR step` THEN ASM_REWRITE_TAC[SOURCE_LAZY_DELTA_STEP]; ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_DELTA_PROJ_RIGHT_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`; `r:source_calls`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `source_bind (source_tryUnfoldProjApp r env d a) (\ap. match ap with
      SOME a2 -> source_deltaQuick mode r env d a2 b | NONE -> source_deltaRight mode r env d a b)=INR step` ASSUME_TAC THENL
     [UNDISCH_TAC `source_lazyDeltaStep mode r env d a b=INR step` THEN ASM_REWRITE_TAC[SOURCE_LAZY_DELTA_STEP]; ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_DELTA_PROJ_LEFT_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`; `r:source_calls`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `source_lazyDeltaStep mode r env d a b=INR step` THEN ASM_REWRITE_TAC[SOURCE_LAZY_DELTA_STEP; injectivity "sum"] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_DELTA_STEP_SEM]]);;
let source_lazy_step_sound_theorems = [
 "SOURCE_TRY_PROJ_SUCCESS",SOURCE_TRY_PROJ_SUCCESS;
 "SOURCE_DELTA_PROJ_RIGHT_SOUND",SOURCE_DELTA_PROJ_RIGHT_SOUND;
 "SOURCE_DELTA_PROJ_LEFT_SOUND",SOURCE_DELTA_PROJ_LEFT_SOUND;
 "SOURCE_DELTA_SAME_SOUND",SOURCE_DELTA_SAME_SOUND;
 "SOURCE_LAZY_DELTA_STEP_SOUND",SOURCE_LAZY_DELTA_STEP_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE LAZY STEP SOUND VERIFIED] %s\n%!" name) source_lazy_step_sound_theorems;;
