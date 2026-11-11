(* Exact hint-directed lazy delta dispatch, retaining projection priority and
   the reversed-spine quick path before simultaneous unfolding. *)
open Con_leche;;
open Source_defeq_body;;
open Source_shift_spine;;
open Source_shift_offset;;
open Source_shift_delta;;
open Source_delta_frames;;
let SOURCE_DEPTH_SAME_HEADS = prove
 (`!a b p. source_sameConstHeads(source_depthShift p a)(source_depthShift p b) <=> source_sameConstHeads a b`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_SAME_CONST_HEADS] THEN
  TRY(REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN NO_TAC) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn a0`(cases "kexpr")) THEN STRUCT_CASES_TAC(ISPEC `getAppFn a0'`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_DEPTH_DELTA_PROJ_RIGHT = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\ p<=d /\
   source_frame d a /\ source_frame d b ==>
   source_bind(source_tryUnfoldProjApp r env(SUC d)(source_depthShift p b))(\bp. match bp with
    SOME b2 -> source_deltaQuick mode r env(SUC d)(source_depthShift p a)b2
    | NONE -> source_deltaLeft mode r env(SUC d)(source_depthShift p a)(source_depthShift p b))=
   source_depthMap(source_deltaDepthShift p)(source_bind(source_tryUnfoldProjApp r env d b)(\bp. match bp with
    SOME b2 -> source_deltaQuick mode r env d a b2 | NONE -> source_deltaLeft mode r env d a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN
  EXISTS_TAC `source_optionMap(source_depthShift p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_TRY_PROJECTION THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `bp:kexpr option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `b2:kexpr` SUBST_ALL_TAC)(ISPEC `bp:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP] THENL
   [MATCH_MP_TAC SOURCE_DEPTH_DELTA_LEFT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_DEPTH_DELTA_QUICK THEN ASM_MESON_TAC[SOURCE_TRY_PROJECTION_FRAME]]);;
let SOURCE_DEPTH_DELTA_PROJ_LEFT = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\ p<=d /\
   source_frame d a /\ source_frame d b ==>
   source_bind(source_tryUnfoldProjApp r env(SUC d)(source_depthShift p a))(\ap. match ap with
    SOME a2 -> source_deltaQuick mode r env(SUC d)a2(source_depthShift p b)
    | NONE -> source_deltaRight mode r env(SUC d)(source_depthShift p a)(source_depthShift p b))=
   source_depthMap(source_deltaDepthShift p)(source_bind(source_tryUnfoldProjApp r env d a)(\ap. match ap with
    SOME a2 -> source_deltaQuick mode r env d a2 b | NONE -> source_deltaRight mode r env d a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN
  EXISTS_TAC `source_optionMap(source_depthShift p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_TRY_PROJECTION THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `ap:kexpr option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `a2:kexpr` SUBST_ALL_TAC)(ISPEC `ap:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP] THENL
   [MATCH_MP_TAC SOURCE_DEPTH_DELTA_RIGHT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_DEPTH_DELTA_QUICK THEN ASM_MESON_TAC[SOURCE_TRY_PROJECTION_FRAME]]);;
let SOURCE_DEPTH_LAZY_DELTA_STEP = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\ p<=d /\
   source_frame d a /\ source_frame d b ==>
   source_lazyDeltaStep mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=
   source_depthMap(source_deltaDepthShift p)(source_lazyDeltaStep mode r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LAZY_DELTA_STEP;SOURCE_DEPTH_UNFOLDABLE;SOURCE_DEPTH_HEAD_HINT;SOURCE_DEPTH_SAME_HEADS;LET_DEF;LET_END_DEF] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_DEFEQ_SPINE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_INR;SOURCE_DEPTH_MAP;SOURCE_DELTA_DEPTH_SHIFT]) THEN
  TRY(MATCH_MP_TAC SOURCE_DEPTH_DELTA_LEFT THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC SOURCE_DEPTH_DELTA_RIGHT THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC SOURCE_DEPTH_DELTA_BOTH THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC SOURCE_DEPTH_DELTA_PROJ_RIGHT THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC SOURCE_DEPTH_DELTA_PROJ_LEFT THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_DELTA_DEPTH_SHIFT] THEN
  MATCH_MP_TAC SOURCE_DEPTH_DELTA_BOTH THEN ASM_REWRITE_TAC[]);;
let source_shift_lazy_step_theorems = [
 "SOURCE_DEPTH_SAME_HEADS",SOURCE_DEPTH_SAME_HEADS;
 "SOURCE_DEPTH_DELTA_PROJ_RIGHT",SOURCE_DEPTH_DELTA_PROJ_RIGHT;
 "SOURCE_DEPTH_DELTA_PROJ_LEFT",SOURCE_DEPTH_DELTA_PROJ_LEFT;
 "SOURCE_DEPTH_LAZY_DELTA_STEP",SOURCE_DEPTH_LAZY_DELTA_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT LAZY STEP VERIFIED] %s\n%!" name)source_shift_lazy_step_theorems;;
