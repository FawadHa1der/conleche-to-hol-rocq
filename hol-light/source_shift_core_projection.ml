(* Exact core projection input selection and output transport. A declined
   projection returns the original node, as in the pinned source dispatcher. *)
open Con_leche;;
open Source_whnf_core;;
open Source_shift_projection;;
let SOURCE_CORE_PROJECTION_INPUT_FRAME = prove
 (`!env r cheap d pe c. source_callsFrames env r /\ source_frame d pe /\
   (if cheap then source_call_whnfcore r T env d pe else source_call_whnf r env d pe)=INR c ==> source_frame d c`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_DEPTH_CORE_PROJECTION_INPUT = prove
 (`!env r cheap p d pe. source_callsShift env r /\ p<=d /\ source_frame d pe ==>
   (if cheap then source_call_whnfcore r T env(SUC d)(source_depthShift p pe) else source_call_whnf r env(SUC d)(source_depthShift p pe))=
   source_depthMap(source_depthShift p)(if cheap then source_call_whnfcore r T env d pe else source_call_whnf r env d pe)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT]);;
let SOURCE_CORE_PROJECTION_BODY_FRAME = prove
 (`!env r mode cheap d sn i pe v. source_callsFrames env r /\ source_frame d pe /\
   source_whnfCoreBody mode r env cheap d(EProj sn i pe)=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_CORE_BODY;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `source_frame d c` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CORE_PROJECTION_INPUT_FRAME];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `step:kexpr option`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `out:kexpr` SUBST_ALL_TAC)(ISPEC `step:kexpr option`(cases "option")) THEN
  REWRITE_TAC[injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_REDUCE_PROJECTION_FRAME;SOURCE_FRAME_PROJ]);;
let SOURCE_DEPTH_CORE_PROJECTION_BODY = prove
 (`!env r mode cheap p d sn i pe. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d pe ==>
   source_whnfCoreBody mode r env cheap(SUC d)(source_depthShift p(EProj sn i pe))=
   source_depthMap(source_depthShift p)(source_whnfCoreBody mode r env cheap d(EProj sn i pe))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_WHNF_CORE_BODY] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_CORE_PROJECTION_INPUT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `c:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d c` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CORE_PROJECTION_INPUT_FRAME];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_optionMap(source_depthShift p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_REDUCE_PROJECTION THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `step:kexpr option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `out:kexpr` SUBST_ALL_TAC)(ISPEC `step:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_MAP;SOURCE_DEPTH_SHIFT] THEN
  ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT;SOURCE_REDUCE_PROJECTION_FRAME]);;
let source_shift_core_projection_theorems=[
 "SOURCE_CORE_PROJECTION_INPUT_FRAME",SOURCE_CORE_PROJECTION_INPUT_FRAME;
 "SOURCE_DEPTH_CORE_PROJECTION_INPUT",SOURCE_DEPTH_CORE_PROJECTION_INPUT;
 "SOURCE_CORE_PROJECTION_BODY_FRAME",SOURCE_CORE_PROJECTION_BODY_FRAME;
 "SOURCE_DEPTH_CORE_PROJECTION_BODY",SOURCE_DEPTH_CORE_PROJECTION_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT CORE PROJECTION VERIFIED] %s\n%!" name)source_shift_core_projection_theorems;;
