(* Continued lazy-delta comparisons retain source frames, independently of
   semantic equality. Verdict-only results carry no expression payload. *)
open Con_leche;;
open Source_defeq_body;;
open Source_lazy_step_sound;;
open Source_shift_calls;;
open Source_normal_frames;;
let SOURCE_DELTA_FRAMED = new_recursive_definition source_delta_step_RECURSION
 `(!d a b. source_deltaFramed d(SourceDeltaCont a b) <=> source_frame d a /\ source_frame d b) /\
  (!d. source_deltaFramed d SourceDeltaEq <=> T) /\
  (!d. source_deltaFramed d SourceDeltaDiff <=> T) /\
  (!d. source_deltaFramed d SourceDeltaUnknown <=> T)`;;
let SOURCE_DELTA_FRAME_RESULT = new_definition
 `source_deltaFrameResult d(res:source_error+source_delta_step) <=> !q. res=INR q ==> source_deltaFramed d q`;;
let SOURCE_DELTA_FRAME_RESULT_CASES = prove
 (`(!d err. source_deltaFrameResult d(INL err)) /\
   (!d q. source_deltaFrameResult d(INR q) <=> source_deltaFramed d q)`,
  REWRITE_TAC[SOURCE_DELTA_FRAME_RESULT;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_DELTA_FRAME_BIND = prove
 (`!d. !x:source_error+A. !k:A->source_error+source_delta_step.
   source_deltaFrameResult d(source_bind x k) <=> !a. x=INR a ==> source_deltaFrameResult d(k a)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND;SOURCE_DELTA_FRAME_RESULT_CASES;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_DELTA_QUICK_FRAMES = prove
 (`!env r mode d a b. source_frame d a /\ source_frame d b ==>
   source_deltaFrameResult d(source_deltaQuick mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_QUICK;SOURCE_DELTA_FRAME_BIND] THEN
  X_GEN_TAC `q:bool option` THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `ok:bool` SUBST_ALL_TAC)(ISPEC `q:bool option`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_DELTA_FRAME_RESULT_CASES;SOURCE_DELTA_FRAMED] THEN
  BOOL_CASES_TAC `ok:bool` THEN REWRITE_TAC[SOURCE_DELTA_FRAMED]);;
let SOURCE_DELTA_LEFT_FRAMES = prove
 (`!env r mode d a b. source_callsFrames env r /\ source_envScoped env /\ source_frame d a /\ source_frame d b ==>
   source_deltaFrameResult d(source_deltaLeft mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_LEFT] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env a`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_DELTA_FRAME_RESULT_CASES;SOURCE_DELTA_FRAMED;SOURCE_DELTA_FRAME_BIND] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_DELTA_QUICK_FRAMES THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_DELTA_OUTPUT_FRAME]);;
let SOURCE_DELTA_RIGHT_FRAMES = prove
 (`!env r mode d a b. source_callsFrames env r /\ source_envScoped env /\ source_frame d a /\ source_frame d b ==>
   source_deltaFrameResult d(source_deltaRight mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_RIGHT] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `b2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env b`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_DELTA_FRAME_RESULT_CASES;SOURCE_DELTA_FRAMED;SOURCE_DELTA_FRAME_BIND] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_DELTA_QUICK_FRAMES THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_DELTA_OUTPUT_FRAME]);;
let SOURCE_DELTA_BOTH_FRAMES = prove
 (`!env r mode d a b. source_callsFrames env r /\ source_envScoped env /\ source_frame d a /\ source_frame d b ==>
   source_deltaFrameResult d(source_deltaBoth mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_BOTH] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env a`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_DELTA_FRAME_RESULT_CASES;SOURCE_DELTA_FRAMED;SOURCE_DELTA_FRAME_BIND] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `b2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env b`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_DELTA_FRAME_RESULT_CASES;SOURCE_DELTA_FRAMED;SOURCE_DELTA_FRAME_BIND] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_DELTA_QUICK_FRAMES THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_DELTA_OUTPUT_FRAME]);;
let SOURCE_TRY_PROJECTION_FRAME = prove
 (`!env r d e v. source_callsFrames env r /\ source_frame d e /\ source_tryUnfoldProjApp r env d e=INR(SOME v) ==>
   source_frame d v`,
  REWRITE_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES] THEN MESON_TAC[SOURCE_TRY_PROJ_SUCCESS]);;
let source_delta_frames_theorems = [
 "SOURCE_DELTA_FRAME_RESULT_CASES",SOURCE_DELTA_FRAME_RESULT_CASES;
 "SOURCE_DELTA_FRAME_BIND",SOURCE_DELTA_FRAME_BIND;
 "SOURCE_DELTA_QUICK_FRAMES",SOURCE_DELTA_QUICK_FRAMES;
 "SOURCE_DELTA_LEFT_FRAMES",SOURCE_DELTA_LEFT_FRAMES;
 "SOURCE_DELTA_RIGHT_FRAMES",SOURCE_DELTA_RIGHT_FRAMES;
 "SOURCE_DELTA_BOTH_FRAMES",SOURCE_DELTA_BOTH_FRAMES;
 "SOURCE_TRY_PROJECTION_FRAME",SOURCE_TRY_PROJECTION_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE DELTA FRAMES VERIFIED] %s\n%!" name)source_delta_frames_theorems;;
