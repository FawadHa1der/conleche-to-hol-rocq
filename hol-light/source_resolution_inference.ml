(* Both inference grades preserve the chosen raw name support. These are
   four-slot syntactic contracts on actual source calls, with no semantic
   typing-to-syntax shortcut. *)
open Con_leche;;
open Source_resolution_infer_atoms;;
let SOURCE_APP_RESULT_RESOLVES = prove
 (`!support env r full d a w. source_constsResolve support a /\ source_constsResolve support w ==>
   source_resolutionResult support
    (match w with EForall ty b -> source_bind
     (if full then source_bind(source_call_infer r env d a)(\ta.
       source_bind(source_defeqArg r env d a ta ty)(\eq. source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)
     (\ignored. INR(source_inst1 a 0 b))
    | _ -> source_fail SourceInvalid SourceFormerTelescope)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_RESOLUTION_RESULT_CASES;SOURCE_RESOLUTION_RESULT_BIND;SOURCE_CONSTS_RESOLVE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[]);;
let SOURCE_INFER_APPLICATION_RESOLVES = prove
 (`!support env r full d f a. source_resolutionCalls support env r /\ source_constsResolve support(EApp f a) ==>
   source_resolutionResult support(source_inferBody full r env d(EApp f a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_RESOLUTION_RESULT_BIND] THEN
  X_GEN_TAC `tf:kexpr` THEN DISCH_TAC THEN X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_APP_RESULT_RESOLVES THEN ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS]);;
let SOURCE_INFER_LAMBDA_RESOLVES = prove
 (`!support env r full d A body. source_resolutionCalls support env r /\ source_constsResolve support(ELam A body) ==>
   source_resolutionResult support(source_inferBody full r env d(ELam A body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve support(source_inst1(EFVar d A)0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_RESOLUTION_RESULT_BIND;SOURCE_RESOLUTION_RESULT_CASES;SOURCE_CONSTS_RESOLVE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RESOLVE_ABSTRACT THEN
  ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS]);;
let SOURCE_INFER_PI_RESOLVES = prove
 (`!support env r full d A body.
   source_resolutionResult support(source_inferBody full r env d(EForall A body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_RESOLUTION_RESULT_BIND;SOURCE_RESOLUTION_RESULT_CASES;SOURCE_CONSTS_RESOLVE]);;
let SOURCE_INFER_LET_RESOLVES = prove
 (`!support env r full d A v body. source_resolutionCalls support env r /\ source_constsResolve support(ELet A v body) ==>
   source_resolutionResult support(source_inferBody full r env d(ELet A v body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_RESOLUTION_RESULT_BIND] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RESOLUTION_RESULT_INFER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[]);;
let SOURCE_INFER_PROJECTION_RESOLVES = prove
 (`!support env r full d sn i e. source_resolutionCalls support env r /\ source_resolutionProjections support env /\
   source_constsResolve support(EProj sn i e) ==>
   source_resolutionResult support(source_inferBody full r env d(EProj sn i e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_RESOLUTION_RESULT_BIND] THEN
  X_GEN_TAC `te:kexpr` THEN DISCH_TAC THEN X_GEN_TAC `w:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_constsResolve support te` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support w` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RESOLUTION_RESULT] THEN X_GEN_TAC `v:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_PROJECTION_RESOLVES THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`sn:kname`;`i:num`;`e:kexpr`;`w:kexpr`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_INFER_BODY_RESOLVES = prove
 (`!support env r full d e ty. source_resolutionCalls support env r /\
   source_resolutionTypes support env /\ source_resolutionProjections support env /\
   source_constsResolve support e /\ source_inferBody full r env d e=INR ty ==>
   source_constsResolve support ty`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_RESOLUTION_RESULT;SOURCE_INFER_ATOMIC_RESOLVES;SOURCE_INFER_VARIABLE_RESOLVES;
   SOURCE_INFER_CONSTANT_RESOLVES;SOURCE_INFER_LITERAL_RESOLVES;SOURCE_INFER_APPLICATION_RESOLVES;
   SOURCE_INFER_LAMBDA_RESOLVES;SOURCE_INFER_PI_RESOLVES;SOURCE_INFER_LET_RESOLVES;SOURCE_INFER_PROJECTION_RESOLVES]);;
let SOURCE_INFER_BOTH_RESOLVE = prove
 (`!support env r d e ty. source_resolutionCalls support env r /\
   source_resolutionTypes support env /\ source_resolutionProjections support env /\ source_constsResolve support e ==>
   (source_inferFullBody r env d e=INR ty ==> source_constsResolve support ty) /\
   (source_inferOnlyBody(source_ioView r)env d e=INR ty ==> source_constsResolve support ty)`,
  REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_ONLY_BODY] THEN
  MESON_TAC[SOURCE_INFER_BODY_RESOLVES;SOURCE_RESOLUTION_IO_VIEW]);;
let source_resolution_inference_theorems=[
 "SOURCE_APP_RESULT_RESOLVES",SOURCE_APP_RESULT_RESOLVES;
 "SOURCE_INFER_APPLICATION_RESOLVES",SOURCE_INFER_APPLICATION_RESOLVES;
 "SOURCE_INFER_LAMBDA_RESOLVES",SOURCE_INFER_LAMBDA_RESOLVES;
 "SOURCE_INFER_PI_RESOLVES",SOURCE_INFER_PI_RESOLVES;
 "SOURCE_INFER_LET_RESOLVES",SOURCE_INFER_LET_RESOLVES;
 "SOURCE_INFER_PROJECTION_RESOLVES",SOURCE_INFER_PROJECTION_RESOLVES;
 "SOURCE_INFER_BODY_RESOLVES",SOURCE_INFER_BODY_RESOLVES;
 "SOURCE_INFER_BOTH_RESOLVE",SOURCE_INFER_BOTH_RESOLVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION INFERENCE VERIFIED] %s\n%!" name)source_resolution_inference_theorems;;
