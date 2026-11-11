(* Complete structural inference-body equivariance. Environment closure is
   the existing stored declaration and projection invariant. No semantic
   inference hypothesis is used in this stage of the mutual structural proof. *)
open Con_leche;;
open Source_inference;;
open Source_projection_frames;;
open Source_shift_calls;;
open Source_shift_infer_guards;;
open Source_shift_infer_atoms;;
open Source_shift_application;;
open Source_shift_binders;;
open Source_shift_pi;;
let SOURCE_DEPTH_INFER_PROJ = prove
 (`!env r full p d sn i e. source_callsShift env r /\ source_callsFrames env r /\ source_projectionScoped env /\
   p<=d /\ source_frame d(EProj sn i e) ==>
   source_inferBody full r env(SUC d)(source_depthShift p(EProj sn i e))=
    source_depthMap(source_depthShift p)(source_inferBody full r env d(EProj sn i e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_PROJ] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INFER_BODY] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `te:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d te` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_INFER_PROJECTION THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_INFER_BODY = prove
 (`!env r full p d e. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   source_projectionScoped env /\ p<=d /\ source_frame d e ==>
   source_inferBody full r env(SUC d)(source_depthShift p e)=
    source_depthMap(source_depthShift p)(source_inferBody full r env d e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_DEPTH_INFER_ATOMIC;SOURCE_DEPTH_INFER_VARIABLE;SOURCE_DEPTH_INFER_CONSTANT;
   SOURCE_DEPTH_INFER_LITERAL;SOURCE_DEPTH_INFER_APPLICATION;SOURCE_DEPTH_INFER_LAMBDA;
   SOURCE_DEPTH_INFER_PI;SOURCE_DEPTH_INFER_LET;SOURCE_DEPTH_INFER_PROJ]);;
let SOURCE_DEPTH_INFER_FULL = prove
 (`!env r. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\ source_projectionScoped env ==>
   source_unaryShift(source_inferFullBody r env)`,
  REWRITE_TAC[SOURCE_UNARY_SHIFT;SOURCE_INFER_FULL_BODY] THEN MESON_TAC[SOURCE_DEPTH_INFER_BODY]);;
let SOURCE_DEPTH_INFER_ONLY = prove
 (`!env r. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\ source_projectionScoped env ==>
   source_unaryShift(source_inferOnlyBody(source_ioView r)env)`,
  REWRITE_TAC[SOURCE_UNARY_SHIFT;SOURCE_INFER_ONLY_BODY] THEN
  MESON_TAC[SOURCE_DEPTH_INFER_BODY;SOURCE_IO_VIEW_SHIFT;SOURCE_IO_VIEW_FRAMES]);;
let source_shift_inference_theorems = [
 "SOURCE_DEPTH_INFER_PROJ",SOURCE_DEPTH_INFER_PROJ;
 "SOURCE_DEPTH_INFER_BODY",SOURCE_DEPTH_INFER_BODY;
 "SOURCE_DEPTH_INFER_FULL",SOURCE_DEPTH_INFER_FULL;
 "SOURCE_DEPTH_INFER_ONLY",SOURCE_DEPTH_INFER_ONLY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT INFERENCE VERIFIED] %s\n%!" name)source_shift_inference_theorems;;
