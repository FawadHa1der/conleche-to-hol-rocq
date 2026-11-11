(* Syntactic frame preservation for exact inference results. The result
   predicate imposes no condition on failure, and introduces no semantic law. *)
open Con_leche;;
open Source_inference;;
open Source_constants;;
open Source_value_scope;;
open Source_shift_calls;;
let SOURCE_FRAME_RESULT = new_definition
 `source_frameResult d (res:source_error+kexpr) <=> !v. res=INR v ==> source_frame d v`;;
let SOURCE_FRAME_RESULT_CASES = prove
 (`(!d err. source_frameResult d(INL err)) /\
   (!d v. source_frameResult d(INR v) <=> source_frame d v) /\
   (!d k reason. source_frameResult d(source_fail k reason))`,
  REWRITE_TAC[SOURCE_FRAME_RESULT;SOURCE_FAIL;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_FRAME_RESULT_BIND = prove
 (`!d. !x:source_error+A. !k:A->source_error+kexpr.
   source_frameResult d(source_bind x k) <=> !a. x=INR a ==> source_frameResult d(k a)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND;SOURCE_FRAME_RESULT_CASES;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_FRAME_RESULT_INFER = prove
 (`!env r d e. source_callsFrames env r /\ source_frame d e ==>
   source_frameResult d(source_call_infer r env d e)`,
  REWRITE_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_FRAME_RESULT] THEN MESON_TAC[]);;
let SOURCE_FRAME_RESULT_WHNF = prove
 (`!env r d e. source_callsFrames env r /\ source_frame d e ==>
   source_frameResult d(source_call_whnf r env d e)`,
  REWRITE_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_FRAME_RESULT] THEN MESON_TAC[]);;
let SOURCE_STORED_TYPE_FRAME = prove
 (`!env c ci d us. source_envScoped env /\ Env_find env c=SOME ci ==>
   source_frame d(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN
  REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN
  ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS]);;
let SOURCE_INFER_VARIABLE_FRAME = prove
 (`!env r full d i ty. source_frame d(EFVar i ty) ==>
   source_frameResult d(source_inferBody full r env d(EFVar i ty))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INFER_BODY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FRAME_RESULT_CASES] THEN ASM_MESON_TAC[SOURCE_FRAME_FVAR_TYPE]);;
let SOURCE_INFER_CONSTANT_FRAME = prove
 (`!env r full d c us. source_envScoped env ==>
   source_frameResult d(source_inferBody full r env d(EConst c us))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INFER_BODY] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)(ISPEC `Env_find env c`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_UNKNOWN_CONST;SOURCE_FRAME_RESULT_BIND;SOURCE_FRAME_RESULT_CASES] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[SOURCE_FRAME_RESULT_CASES];
    ASM_MESON_TAC[SOURCE_STORED_TYPE_FRAME]]);;
let SOURCE_INFER_LITERAL_FRAME = prove
 (`!env r full d lit. source_frameResult d(source_inferBody full r env d(ELit lit))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `lit:kliteral`(cases "kliteral")) THEN
  REWRITE_TAC[SOURCE_INFER_BODY] THEN COND_CASES_TAC THEN REWRITE_TAC[SOURCE_FRAME_RESULT_CASES] THEN
  MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND]);;
let SOURCE_INFER_ATOMIC_FRAME = prove
 (`(!env r full d i. source_frameResult d(source_inferBody full r env d(EBVar i))) /\
   (!env r full d u. source_frameResult d(source_inferBody full r env d(ESort u)))`,
  REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_FRAME_RESULT_CASES] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND]);;
let source_inference_frame_atoms_theorems = [
 "SOURCE_FRAME_RESULT_CASES",SOURCE_FRAME_RESULT_CASES;
 "SOURCE_FRAME_RESULT_BIND",SOURCE_FRAME_RESULT_BIND;
 "SOURCE_FRAME_RESULT_INFER",SOURCE_FRAME_RESULT_INFER;
 "SOURCE_FRAME_RESULT_WHNF",SOURCE_FRAME_RESULT_WHNF;
 "SOURCE_STORED_TYPE_FRAME",SOURCE_STORED_TYPE_FRAME;
 "SOURCE_INFER_VARIABLE_FRAME",SOURCE_INFER_VARIABLE_FRAME;
 "SOURCE_INFER_CONSTANT_FRAME",SOURCE_INFER_CONSTANT_FRAME;
 "SOURCE_INFER_LITERAL_FRAME",SOURCE_INFER_LITERAL_FRAME;
 "SOURCE_INFER_ATOMIC_FRAME",SOURCE_INFER_ATOMIC_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE INFERENCE FRAME ATOMS VERIFIED] %s\n%!" name)source_inference_frame_atoms_theorems;;
