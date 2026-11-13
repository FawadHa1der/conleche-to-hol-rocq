(* Actual outer weak-head normalization preserves support. Native reduction
   keeps its source priority, followed by the stored definition body. *)
open Con_leche;;
open Source_resolution_core;;
let SOURCE_RESOLUTION_VALUES = new_definition
 `source_resolutionValues support env <=> !c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==>
   source_constsResolve support value`;;
let SOURCE_DELTA_RESOLVES = prove
 (`!support env e out. source_resolutionValues support env /\ source_constsResolve support e /\
   source_unfoldDefinition env e=SOME out ==> source_constsResolve support out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`e:kexpr`;`out:kexpr`]SOURCE_UNFOLD_DEFINITION_SPEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `us:klevel list`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `value:kexpr`(X_CHOOSE_THEN `hint:reducibility_hint` STRIP_ASSUME_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RESOLVE_APPS THEN
  REWRITE_TAC[SOURCE_RESOLVE_LEVELS] THEN ASM_MESON_TAC[SOURCE_RESOLUTION_VALUES;SOURCE_RESOLVE_ARGS]);;
let SOURCE_WHNF_STEP_RESOLVES = prove
 (`!support r env d k e. source_resolutionCalls support env r /\ source_resolutionValues support env /\
   source_resolutionNative support env /\ source_constsResolve support e /\
   (!v. source_constsResolve support v ==> source_resolutionResult support(k v)) ==>
   source_resolutionResult support(source_whnfStep r env d k e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_WHNF_STEP;SOURCE_RESOLUTION_RESULT_BIND] THEN
  X_GEN_TAC `e1:kexpr` THEN DISCH_TAC THEN X_GEN_TAC `step:kexpr option` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_constsResolve support e1` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `e2:kexpr` SUBST_ALL_TAC)(ISPEC `step:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES] THENL
   [DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `e2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env e1`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES] THEN ASM_MESON_TAC[SOURCE_DELTA_RESOLVES];
    ASM_MESON_TAC[SOURCE_NATIVE_RESOLVES]]);;
let SOURCE_WHNF_LOOP_RESOLVES = prove
 (`!n support r env d e. source_resolutionCalls support env r /\ source_resolutionValues support env /\
   source_resolutionNative support env /\ source_constsResolve support e ==>
   source_resolutionResult support(source_whnfLoop r env d n e)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_LOOP;SOURCE_RESOLUTION_RESULT_CASES] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_WHNF_STEP_RESOLVES THEN ASM_MESON_TAC[]);;
let SOURCE_WHNF_BODY_RESOLVES = prove
 (`!support env r d e v. source_resolutionCalls support env r /\ source_resolutionValues support env /\
   source_resolutionNative support env /\ source_constsResolve support e /\ source_whnfBody r env d e=INR v ==>
   source_constsResolve support v`,
  REWRITE_TAC[SOURCE_WHNF_BODY] THEN MESON_TAC[SOURCE_WHNF_LOOP_RESOLVES;SOURCE_RESOLUTION_RESULT]);;
let source_resolution_normal_theorems=[
 "SOURCE_DELTA_RESOLVES",SOURCE_DELTA_RESOLVES;
 "SOURCE_WHNF_STEP_RESOLVES",SOURCE_WHNF_STEP_RESOLVES;
 "SOURCE_WHNF_LOOP_RESOLVES",SOURCE_WHNF_LOOP_RESOLVES;
 "SOURCE_WHNF_BODY_RESOLVES",SOURCE_WHNF_BODY_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION NORMAL VERIFIED] %s\n%!" name)source_resolution_normal_theorems;;
