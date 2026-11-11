(* Both actual inference grades preserve hereditary frames independently of
   the semantic model. This is one component of the structural knot proof. *)
open Con_leche;;
open Source_inference;;
open Source_shift_calls;;
open Source_inference_frame_atoms;;
open Source_inference_frame_compound;;
let SOURCE_INFER_BODY_FRAME_RESULT = prove
 (`!env r full d e. source_callsFrames env r /\ source_envScoped env /\ source_projectionScoped env /\ source_frame d e ==>
   source_frameResult d(source_inferBody full r env d e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_INFER_ATOMIC_FRAME;SOURCE_INFER_VARIABLE_FRAME;SOURCE_INFER_CONSTANT_FRAME;
   SOURCE_INFER_LITERAL_FRAME;SOURCE_INFER_APPLICATION_FRAME;SOURCE_INFER_LAMBDA_FRAME;
   SOURCE_INFER_PI_FRAME;SOURCE_INFER_LET_FRAME;SOURCE_INFER_PROJECTION_FRAME]);;
let SOURCE_INFER_BODY_FRAME = prove
 (`!env r full d e ty. source_callsFrames env r /\ source_envScoped env /\ source_projectionScoped env /\
   source_frame d e /\ source_inferBody full r env d e=INR ty ==> source_frame d ty`,
  MESON_TAC[SOURCE_INFER_BODY_FRAME_RESULT;SOURCE_FRAME_RESULT]);;
let SOURCE_INFER_FULL_FRAMES = prove
 (`!env r. source_callsFrames env r /\ source_envScoped env /\ source_projectionScoped env ==>
   source_unaryFrames(source_inferFullBody r env)`,
  REWRITE_TAC[SOURCE_UNARY_FRAMES;SOURCE_INFER_FULL_BODY] THEN MESON_TAC[SOURCE_INFER_BODY_FRAME]);;
let SOURCE_INFER_ONLY_FRAMES = prove
 (`!env r. source_callsFrames env r /\ source_envScoped env /\ source_projectionScoped env ==>
   source_unaryFrames(source_inferOnlyBody(source_ioView r)env)`,
  REWRITE_TAC[SOURCE_UNARY_FRAMES;SOURCE_INFER_ONLY_BODY] THEN
  MESON_TAC[SOURCE_INFER_BODY_FRAME;SOURCE_IO_VIEW_FRAMES]);;
let source_inference_frames_theorems = [
 "SOURCE_INFER_BODY_FRAME_RESULT",SOURCE_INFER_BODY_FRAME_RESULT;
 "SOURCE_INFER_BODY_FRAME",SOURCE_INFER_BODY_FRAME;
 "SOURCE_INFER_FULL_FRAMES",SOURCE_INFER_FULL_FRAMES;
 "SOURCE_INFER_ONLY_FRAMES",SOURCE_INFER_ONLY_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE INFERENCE FRAMES VERIFIED] %s\n%!" name)source_inference_frames_theorems;;
