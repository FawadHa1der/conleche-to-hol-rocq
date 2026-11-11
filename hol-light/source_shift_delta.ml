(* Exact lazy-delta quick results and one-sided unfolding under shifting. *)
open Con_leche;;
open Source_defeq_body;;
open Source_shift_quick;;
open Source_shift_reduction;;
open Source_normal_frames;;
let SOURCE_DELTA_DEPTH_SHIFT = new_recursive_definition source_delta_step_RECURSION
 `(!p a b. source_deltaDepthShift p(SourceDeltaCont a b)=SourceDeltaCont(source_depthShift p a)(source_depthShift p b)) /\
  (!p. source_deltaDepthShift p SourceDeltaEq=SourceDeltaEq) /\
  (!p. source_deltaDepthShift p SourceDeltaDiff=SourceDeltaDiff) /\
  (!p. source_deltaDepthShift p SourceDeltaUnknown=SourceDeltaUnknown)`;;
let SOURCE_DEPTH_DELTA_QUICK = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_deltaQuick mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=
    source_depthMap(source_deltaDepthShift p)(source_deltaQuick mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_QUICK] THEN
  SUBGOAL_THEN `source_quickDefEq mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_quickDefEq mode r env d a b`
   SUBST1_TAC THENL [MATCH_MP_TAC SOURCE_DEPTH_QUICK_DEFEQ THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN X_GEN_TAC `q:bool option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `ok:bool` SUBST_ALL_TAC)(ISPEC `q:bool option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_DELTA_DEPTH_SHIFT] THEN BOOL_CASES_TAC `ok:bool` THEN REWRITE_TAC[SOURCE_DELTA_DEPTH_SHIFT]);;
let SOURCE_DEPTH_DELTA_LEFT = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   p<=d /\ source_frame d a /\ source_frame d b ==>
   source_deltaLeft mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=
    source_depthMap(source_deltaDepthShift p)(source_deltaLeft mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_LEFT] THEN ASM_SIMP_TAC[SOURCE_DEPTH_UNFOLD_DEFINITION] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env a`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_MAP;SOURCE_DELTA_DEPTH_SHIFT] THEN
  SUBGOAL_THEN `source_frame d a2` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_DELTA_QUICK THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_DEPTH_DELTA_RIGHT = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   p<=d /\ source_frame d a /\ source_frame d b ==>
   source_deltaRight mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=
    source_depthMap(source_deltaDepthShift p)(source_deltaRight mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_RIGHT] THEN ASM_SIMP_TAC[SOURCE_DEPTH_UNFOLD_DEFINITION] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `b2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env b`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_MAP;SOURCE_DELTA_DEPTH_SHIFT] THEN
  SUBGOAL_THEN `source_frame d b2` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_DELTA_QUICK THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_DEPTH_DELTA_BOTH = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   p<=d /\ source_frame d a /\ source_frame d b ==>
   source_deltaBoth mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=
    source_depthMap(source_deltaDepthShift p)(source_deltaBoth mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_BOTH] THEN ASM_SIMP_TAC[SOURCE_DEPTH_UNFOLD_DEFINITION] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env a`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_MAP;SOURCE_DELTA_DEPTH_SHIFT] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `b2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env b`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_MAP;SOURCE_DELTA_DEPTH_SHIFT] THEN
  SUBGOAL_THEN `source_frame d a2 /\ source_frame d b2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `x:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `y:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_DELTA_QUICK THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let source_shift_delta_theorems = [
 "SOURCE_DEPTH_DELTA_QUICK",SOURCE_DEPTH_DELTA_QUICK;
 "SOURCE_DEPTH_DELTA_LEFT",SOURCE_DEPTH_DELTA_LEFT;
 "SOURCE_DEPTH_DELTA_RIGHT",SOURCE_DEPTH_DELTA_RIGHT;
 "SOURCE_DEPTH_DELTA_BOTH",SOURCE_DEPTH_DELTA_BOTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT DELTA VERIFIED] %s\n%!" name)source_shift_delta_theorems;;
