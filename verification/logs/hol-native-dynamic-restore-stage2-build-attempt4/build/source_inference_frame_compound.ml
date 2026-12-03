(* Compound source inference preserves hereditary frames using only the
   recursive structural frame invariant and actual projection-body closure. *)
open Con_leche;;
open Source_inference;;
open Source_frame;;
open Source_io_app;;
open Source_io_let;;
open Source_projection_frames;;
open Source_inference_frame_atoms;;
let SOURCE_APP_RESULT_FRAME = prove
 (`!env r full d a w. source_frame d a /\ source_frame d w ==>
   source_frameResult d
    (match w with EForall ty b -> source_bind
     (if full then source_bind(source_call_infer r env d a)(\ta.
       source_bind(source_defeqArg r env d a ta ty)(\eq. source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)
     (\ignored. INR(source_inst1 a 0 b))
    | _ -> source_fail SourceInvalid SourceFormerTelescope)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FRAME_RESULT_CASES;SOURCE_FRAME_RESULT_BIND;SOURCE_FRAME_PI_PARTS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]);;
let SOURCE_INFER_APPLICATION_FRAME = prove
 (`!env r full d f a. source_callsFrames env r /\ source_frame d(EApp f a) ==>
   source_frameResult d(source_inferBody full r env d(EApp f a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_APP] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_FRAME_RESULT_BIND] THEN
  X_GEN_TAC `tf:kexpr` THEN DISCH_TAC THEN X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_APP_RESULT_FRAME THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_INFER_LAMBDA_FRAME = prove
 (`!env r full d A body. source_callsFrames env r /\ source_frame d(ELam A body) ==>
   source_frameResult d(source_inferBody full r env d(ELam A body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_LAM] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_FRAME_RESULT_BIND;SOURCE_FRAME_RESULT_CASES] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_FRAME_INFERRED_PI THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_FRAME_OPEN]);;
let SOURCE_INFER_PI_FRAME = prove
 (`!env r full d A body. source_frameResult d(source_inferBody full r env d(EForall A body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_FRAME_RESULT_BIND;SOURCE_FRAME_RESULT_CASES] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND]);;
let SOURCE_INFER_LET_FRAME = prove
 (`!env r full d A v body. source_callsFrames env r /\ source_frame d(ELet A v body) ==>
   source_frameResult d(source_inferBody full r env d(ELet A v body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_LET_PARTS] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_FRAME_RESULT_BIND] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_FRAME_RESULT_INFER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[]);;
let SOURCE_INFER_PROJECTION_FRAME = prove
 (`!env r full d sn i e. source_callsFrames env r /\ source_projectionScoped env /\ source_frame d(EProj sn i e) ==>
   source_frameResult d(source_inferBody full r env d(EProj sn i e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_PROJ] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_FRAME_RESULT_BIND] THEN REWRITE_TAC[SOURCE_FRAME_RESULT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_PROJECTION_FRAME THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`sn:kname`;`i:num`;`e:kexpr`;`a':kexpr`] THEN (fun g->print_goal g;ALL_TAC g) THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let source_inference_frame_compound_theorems = [
 "SOURCE_APP_RESULT_FRAME",SOURCE_APP_RESULT_FRAME;
 "SOURCE_INFER_APPLICATION_FRAME",SOURCE_INFER_APPLICATION_FRAME;
 "SOURCE_INFER_LAMBDA_FRAME",SOURCE_INFER_LAMBDA_FRAME;
 "SOURCE_INFER_PI_FRAME",SOURCE_INFER_PI_FRAME;
 "SOURCE_INFER_LET_FRAME",SOURCE_INFER_LET_FRAME;
 "SOURCE_INFER_PROJECTION_FRAME",SOURCE_INFER_PROJECTION_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE INFERENCE FRAME COMPOUND VERIFIED] %s\n%!" name)source_inference_frame_compound_theorems;;
