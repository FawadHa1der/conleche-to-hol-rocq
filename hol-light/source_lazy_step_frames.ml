(* The actual hint and speculative-projection dispatcher retains a frame for
   each continued comparison. Errors and verdicts have no expression payload. *)
open Con_leche;;
open Source_defeq_body;;
open Source_delta_frames;;
let SOURCE_DELTA_PROJ_RIGHT_FRAMES = prove
 (`!env r mode d a b. source_callsFrames env r /\ source_envScoped env /\
   source_frame d a /\ source_frame d b ==>
   source_deltaFrameResult d(source_bind(source_tryUnfoldProjApp r env d b)(\bp. match bp with
    SOME b2 -> source_deltaQuick mode r env d a b2 | NONE -> source_deltaLeft mode r env d a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_FRAME_BIND] THEN
  X_GEN_TAC `bp:kexpr option` THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `b2:kexpr` SUBST_ALL_TAC)(ISPEC `bp:kexpr option`(cases "option")) THEN
  REWRITE_TAC[] THENL
   [MATCH_MP_TAC SOURCE_DELTA_LEFT_FRAMES THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_DELTA_QUICK_FRAMES THEN ASM_MESON_TAC[SOURCE_TRY_PROJECTION_FRAME]]);;
let SOURCE_DELTA_PROJ_LEFT_FRAMES = prove
 (`!env r mode d a b. source_callsFrames env r /\ source_envScoped env /\
   source_frame d a /\ source_frame d b ==>
   source_deltaFrameResult d(source_bind(source_tryUnfoldProjApp r env d a)(\ap. match ap with
    SOME a2 -> source_deltaQuick mode r env d a2 b | NONE -> source_deltaRight mode r env d a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DELTA_FRAME_BIND] THEN
  X_GEN_TAC `ap:kexpr option` THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `a2:kexpr` SUBST_ALL_TAC)(ISPEC `ap:kexpr option`(cases "option")) THEN
  REWRITE_TAC[] THENL
   [MATCH_MP_TAC SOURCE_DELTA_RIGHT_FRAMES THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_DELTA_QUICK_FRAMES THEN ASM_MESON_TAC[SOURCE_TRY_PROJECTION_FRAME]]);;
let SOURCE_LAZY_DELTA_STEP_FRAMES = prove
 (`!env r mode d a b. source_callsFrames env r /\ source_envScoped env /\
   source_frame d a /\ source_frame d b ==>
   source_deltaFrameResult d(source_lazyDeltaStep mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_STEP;LET_DEF;LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_INR;SOURCE_DELTA_FRAME_RESULT_CASES;SOURCE_DELTA_FRAMED]) THEN
  TRY(MATCH_MP_TAC SOURCE_DELTA_LEFT_FRAMES THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC SOURCE_DELTA_RIGHT_FRAMES THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC SOURCE_DELTA_BOTH_FRAMES THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC SOURCE_DELTA_PROJ_RIGHT_FRAMES THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC SOURCE_DELTA_PROJ_LEFT_FRAMES THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_DELTA_FRAME_BIND] THEN GEN_TAC THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DELTA_FRAME_RESULT_CASES;SOURCE_DELTA_FRAMED] THEN
  MATCH_MP_TAC SOURCE_DELTA_BOTH_FRAMES THEN ASM_REWRITE_TAC[]);;
let source_lazy_step_frames_theorems = [
 "SOURCE_DELTA_PROJ_RIGHT_FRAMES",SOURCE_DELTA_PROJ_RIGHT_FRAMES;
 "SOURCE_DELTA_PROJ_LEFT_FRAMES",SOURCE_DELTA_PROJ_LEFT_FRAMES;
 "SOURCE_LAZY_DELTA_STEP_FRAMES",SOURCE_LAZY_DELTA_STEP_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE LAZY STEP FRAMES VERIFIED] %s\n%!" name)source_lazy_step_frames_theorems;;
