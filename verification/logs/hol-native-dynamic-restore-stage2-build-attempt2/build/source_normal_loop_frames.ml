(* The actual self-tail weak-head loop preserves frames at every budget.
   Native execution keeps its source priority over delta unfolding. *)
open Con_leche;;
open Source_whnf_loop;;
open Source_shift_calls;;
open Source_inference_frame_atoms;;
open Source_normal_frames;;
let SOURCE_WHNF_STEP_FRAME = prove
 (`!r env d k e. source_callsFrames env r /\ source_envScoped env /\ source_frame d e /\
   (!v. source_frame d v ==> source_frameResult d(k v)) ==>
   source_frameResult d(source_whnfStep r env d k e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_WHNF_STEP;SOURCE_FRAME_RESULT_BIND] THEN
  X_GEN_TAC `e1:kexpr` THEN DISCH_TAC THEN X_GEN_TAC `step:kexpr option` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d e1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `e2:kexpr` SUBST_ALL_TAC)(ISPEC `step:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_FRAME_RESULT_CASES] THENL
   [DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `e2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env e1`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_FRAME_RESULT_CASES] THEN ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];
    ASM_MESON_TAC[SOURCE_NATIVE_OUTPUT_FRAME]]);;
let SOURCE_WHNF_LOOP_FRAME_RESULT = prove
 (`!n r env d e. source_callsFrames env r /\ source_envScoped env /\ source_frame d e ==>
   source_frameResult d(source_whnfLoop r env d n e)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_LOOP;SOURCE_FRAME_RESULT_CASES] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_WHNF_STEP_FRAME THEN ASM_MESON_TAC[]);;
let SOURCE_WHNF_BODY_FRAMES = prove
 (`!env r. source_callsFrames env r /\ source_envScoped env ==> source_unaryFrames(source_whnfBody r env)`,
  REWRITE_TAC[SOURCE_UNARY_FRAMES;SOURCE_WHNF_BODY] THEN
  MESON_TAC[SOURCE_WHNF_LOOP_FRAME_RESULT;SOURCE_FRAME_RESULT]);;
let source_normal_loop_frames_theorems = [
 "SOURCE_WHNF_STEP_FRAME",SOURCE_WHNF_STEP_FRAME;
 "SOURCE_WHNF_LOOP_FRAME_RESULT",SOURCE_WHNF_LOOP_FRAME_RESULT;
 "SOURCE_WHNF_BODY_FRAMES",SOURCE_WHNF_BODY_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL LOOP FRAMES VERIFIED] %s\n%!" name)source_normal_loop_frames_theorems;;
