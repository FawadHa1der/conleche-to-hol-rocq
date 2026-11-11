(* Exact bounded lazy comparison under annotated depth renaming. The source
   native-fold guard, argument order, verdicts and fuel errors are preserved. *)
open Con_leche;;
open Source_defeq_body;;
open Source_shift_lazy_step;;
open Source_lazy_step_frames;;
open Source_shift_native;;
let SOURCE_LAZY_DEPTH_SHIFT = new_recursive_definition source_lazy_result_RECURSION
 `(!p v. source_lazyDepthShift p(SourceLazyVerdict v)=SourceLazyVerdict v) /\
  (!p a b. source_lazyDepthShift p(SourceLazyStuck a b)=SourceLazyStuck(source_depthShift p a)(source_depthShift p b))`;;
let SOURCE_DEPTH_NO_FVAR = prove
 (`!e p. source_fvarRange(source_depthShift p e)=0 <=> source_fvarRange e=0`,
  MESON_TAC[SOURCE_HAS_FVAR;SOURCE_DEPTH_SHIFT_HAS_FVAR]);;
let SOURCE_DEPTH_NATIVE_PROBE = prove
 (`!env r fold p d e. source_callsShift env r /\ p<=d /\ source_frame d e ==>
   (if fold then source_reduceNat r env(SUC d)(source_depthShift p e) else INR NONE)=
   source_depthMap(source_optionMap(source_depthShift p))(if fold then source_reduceNat r env d e else INR NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP;SOURCE_DEPTH_REDUCE_NAT]);;
let SOURCE_NATIVE_PROBE_FRAME = prove
 (`!env r fold d e v. (if fold then source_reduceNat r env d e else INR NONE)=INR(SOME v) ==>
   source_frame d v`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[injectivity "sum";distinctness "option"] THEN MESON_TAC[SOURCE_NATIVE_OUTPUT_FRAME]);;
let SOURCE_DEPTH_DEFEQ_CALL = prove
 (`!env r p d a b. source_callsShift env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_call_defeq r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_call_defeq r env d a b`,
  MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT]);;
let SOURCE_DEPTH_LAZY_DELTA_LOOP = prove
 (`!n env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   p<=d /\ source_frame d a /\ source_frame d b ==>
   source_lazyDeltaReduction mode r env(SUC d)n(source_depthShift p a)(source_depthShift p b)=
   source_depthMap(source_lazyDepthShift p)(source_lazyDeltaReduction mode r env d n a b)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_REDUCTION;SOURCE_FAIL;SOURCE_DEPTH_MAP] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_DEFEQ_OFFSET;SOURCE_DEPTH_NO_FVAR] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN X_GEN_TAC `off:bool option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `v:bool` SUBST_ALL_TAC)(ISPEC `off:bool option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_LAZY_DEPTH_SHIFT] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_optionMap(source_depthShift p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_NATIVE_PROBE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `an:kexpr option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `a2:kexpr` SUBST_ALL_TAC)(ISPEC `an:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP] THENL
   [ALL_TAC;
    SUBGOAL_THEN `source_frame d a2` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NATIVE_PROBE_FRAME];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_DEPTH_DEFEQ_CALL] THEN
    MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_LAZY_DEPTH_SHIFT]] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_optionMap(source_depthShift p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_NATIVE_PROBE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `bn:kexpr option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `b2:kexpr` SUBST_ALL_TAC)(ISPEC `bn:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP] THENL
   [ALL_TAC;
    SUBGOAL_THEN `source_frame d b2` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NATIVE_PROBE_FRAME];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_DEPTH_DEFEQ_CALL] THEN
    MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_LAZY_DEPTH_SHIFT]] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_deltaDepthShift p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_LAZY_DELTA_STEP THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `q:source_delta_step` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_deltaFramed d q` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LAZY_DELTA_STEP_FRAMES;SOURCE_DELTA_FRAME_RESULT];ALL_TAC] THEN
  UNDISCH_TAC `source_deltaFramed d q` THEN
  STRUCT_CASES_TAC(ISPEC `q:source_delta_step`(cases "source_delta_step")) THEN
  REWRITE_TAC[SOURCE_DELTA_DEPTH_SHIFT;SOURCE_DEPTH_MAP;SOURCE_LAZY_DEPTH_SHIFT] THEN
  ASM_MESON_TAC[SOURCE_DELTA_FRAMED]);;
let source_shift_lazy_loop_theorems = [
 "SOURCE_DEPTH_NO_FVAR",SOURCE_DEPTH_NO_FVAR;
 "SOURCE_DEPTH_NATIVE_PROBE",SOURCE_DEPTH_NATIVE_PROBE;
 "SOURCE_NATIVE_PROBE_FRAME",SOURCE_NATIVE_PROBE_FRAME;
 "SOURCE_DEPTH_DEFEQ_CALL",SOURCE_DEPTH_DEFEQ_CALL;
 "SOURCE_DEPTH_LAZY_DELTA_LOOP",SOURCE_DEPTH_LAZY_DELTA_LOOP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT LAZY LOOP VERIFIED] %s\n%!" name)source_shift_lazy_loop_theorems;;
