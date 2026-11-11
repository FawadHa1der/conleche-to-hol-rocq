(* Projection-pair equality keeps the exact lazy-delta priority and fallback
   operands at every internal loop budget under annotated depth renaming. *)
open Con_leche;;
open Source_defeq_body;;
open Source_shift_projection;;
open Source_shift_lazy_loop;;
let SOURCE_DEPTH_PROJECTION_FALLBACK = prove
 (`!mode env r p d sn i a b. source_callsShift env r /\ source_callsFrames env r /\
   p<=d /\ source_frame d a /\ source_frame d b ==>
   source_bind(source_reduceProjCore mode r env(SUC d)sn i(source_depthShift p a))(\x. match x with
    SOME x -> source_bind(source_reduceProjCore mode r env(SUC d)sn i(source_depthShift p b))(\y. match y with
     SOME y -> source_call_defeq r env(SUC d)x y
     | NONE -> source_call_defeq r env(SUC d)(source_depthShift p a)(source_depthShift p b))
    | NONE -> source_call_defeq r env(SUC d)(source_depthShift p a)(source_depthShift p b))=
   source_bind(source_reduceProjCore mode r env d sn i a)(\x. match x with
    SOME x -> source_bind(source_reduceProjCore mode r env d sn i b)(\y. match y with
     SOME y -> source_call_defeq r env d x y | NONE -> source_call_defeq r env d a b)
    | NONE -> source_call_defeq r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN
  EXISTS_TAC `source_optionMap(source_depthShift p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_REDUCE_PROJECTION THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `oa:kexpr option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `x:kexpr` SUBST_ALL_TAC)(ISPEC `oa:kexpr option`(cases "option")) THEN
  ASM_SIMP_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_DEFEQ_CALL] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_optionMap(source_depthShift p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_REDUCE_PROJECTION THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `ob:kexpr option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `y:kexpr` SUBST_ALL_TAC)(ISPEC `ob:kexpr option`(cases "option")) THEN
  ASM_SIMP_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_DEFEQ_CALL] THEN
  MATCH_MP_TAC SOURCE_DEPTH_DEFEQ_CALL THEN ASM_MESON_TAC[SOURCE_REDUCE_PROJECTION_FRAME]);;
let SOURCE_DEPTH_LAZY_PROJECTION_LOOP = prove
 (`!n mode env r p d sn i a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   p<=d /\ source_frame d a /\ source_frame d b ==>
   source_lazyDeltaProjReduction mode r env(SUC d)sn i n(source_depthShift p a)(source_depthShift p b)=
   source_lazyDeltaProjReduction mode r env d sn i n a b`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_PROJ_REDUCTION] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_deltaDepthShift p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_LAZY_DELTA_STEP THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `q:source_delta_step` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_deltaFramed d q` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_LAZY_DELTA_STEP_FRAMES;SOURCE_DELTA_FRAME_RESULT];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `q:source_delta_step`(cases "source_delta_step")) THEN
  REWRITE_TAC[SOURCE_DELTA_DEPTH_SHIFT;SOURCE_DELTA_FRAMED] THEN
  ASM_MESON_TAC[SOURCE_DEPTH_PROJECTION_FALLBACK]);;
let SOURCE_DEPTH_PROJECTION_PAIR = prove
 (`!mode env r p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   p<=d /\ source_frame d a /\ source_frame d b ==>
   source_defeqProjPair mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_defeqProjPair mode r env d a b`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_DEFEQ_PROJ_PAIR] THEN
  TRY(REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN NO_TAC) THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_DEPTH_LAZY_PROJECTION_LOOP THEN ASM_MESON_TAC[SOURCE_FRAME_PROJ]);;
let source_shift_lazy_projection_theorems = [
 "SOURCE_DEPTH_PROJECTION_FALLBACK",SOURCE_DEPTH_PROJECTION_FALLBACK;
 "SOURCE_DEPTH_LAZY_PROJECTION_LOOP",SOURCE_DEPTH_LAZY_PROJECTION_LOOP;
 "SOURCE_DEPTH_PROJECTION_PAIR",SOURCE_DEPTH_PROJECTION_PAIR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT LAZY PROJECTION VERIFIED] %s\n%!" name)source_shift_lazy_projection_theorems;;
