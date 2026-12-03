(* Application inference transports its actual normalized telescope and exact
   eager argument check. The recursive frame premise is structural only. *)
open Con_leche;;
open Source_inference;;
open Source_io_app;;
open Source_shift_calls;;
open Source_shift_infer_checks;;
let SOURCE_DEPTH_BIND_UNCHANGED = prove
 (`!g:A->B. !x:source_error+C. !k:C->source_error+A. !k':C->source_error+B.
   (!a. x=INR a ==> k' a=source_depthMap g(k a)) ==>
   source_bind x k'=source_depthMap g(source_bind x k)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:source_error+C`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND;SOURCE_DEPTH_MAP;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_DEPTH_APP_RESULT = prove
 (`!env r full p d a w. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d w ==>
   (match source_depthShift p w with EForall ty b -> source_bind
     (if full then source_bind(source_call_infer r env(SUC d)(source_depthShift p a))(\ta.
       source_bind(source_defeqArg r env(SUC d)(source_depthShift p a)ta ty)
         (\eq. source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)
     (\ignored. INR(source_inst1(source_depthShift p a)0 b))
    | _ -> source_fail SourceInvalid SourceFormerTelescope)=
   source_depthMap(source_depthShift p)
    (match w with EForall ty b -> source_bind
     (if full then source_bind(source_call_infer r env d a)(\ta.
       source_bind(source_defeqArg r env d a ta ty)(\eq. source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)
     (\ignored. INR(source_inst1 a 0 b))
    | _ -> source_fail SourceInvalid SourceFormerTelescope)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_FAIL;SOURCE_DEPTH_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP] THEN NO_TAC) THEN
  REWRITE_TAC[SOURCE_FRAME_PI_PARTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(if full then source_bind(source_call_infer r env(SUC d)(source_depthShift p a))(\ta.
      source_bind(source_defeqArg r env(SUC d)(source_depthShift p a)ta(source_depthShift p a0))
        (\eq. source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)=
    (if full then source_bind(source_call_infer r env d a)(\ta.
      source_bind(source_defeqArg r env d a ta a0)(\eq. source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)`
   SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_DEPTH_ARGUMENT_CHECK THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_SHIFT_INST]]);;
let SOURCE_DEPTH_INFER_APPLICATION = prove
 (`!env r full p d f a. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d(EApp f a) ==>
   source_inferBody full r env(SUC d)(source_depthShift p(EApp f a))=
    source_depthMap(source_depthShift p)(source_inferBody full r env d(EApp f a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_APP] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INFER_BODY] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `tf:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d tf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_APP_RESULT THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let source_shift_application_theorems = [
 "SOURCE_DEPTH_BIND_UNCHANGED",SOURCE_DEPTH_BIND_UNCHANGED;
 "SOURCE_DEPTH_APP_RESULT",SOURCE_DEPTH_APP_RESULT;
 "SOURCE_DEPTH_INFER_APPLICATION",SOURCE_DEPTH_INFER_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT APPLICATION VERIFIED] %s\n%!" name)source_shift_application_theorems;;
