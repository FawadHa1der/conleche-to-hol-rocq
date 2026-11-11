(* Success-aware bind transport and six-slot structural induction hypotheses.
   The records are predicates to be proved at the concrete source knot. *)
open Con_leche;;
open Source_inference;;
open Source_knot;;
open Source_depth_gap;;
let SOURCE_DEPTH_BIND_MAP = prove
 (`!f:A->B. !g:C->D. !x:source_error+A. !x':source_error+B. !k:A->source_error+C. !k':B->source_error+D.
   x'=source_depthMap f x /\ (!a. x=INR a ==> k'(f a)=source_depthMap g(k a)) ==>
   source_bind x' k'=source_depthMap g(source_bind x k)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_BIND;injectivity "sum";distinctness "sum"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND;SOURCE_DEPTH_MAP] THEN ASM_MESON_TAC[]);;
let SOURCE_DEPTH_BIND_SAME = prove
 (`!f:A->B. !x:source_error+A. !x':source_error+B. !k:A->source_error+C. !k':B->source_error+C.
   x'=source_depthMap f x /\ (!a. x=INR a ==> k'(f a)=k a) ==>
   source_bind x' k'=source_bind x k`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_BIND;injectivity "sum";distinctness "sum"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND] THEN ASM_MESON_TAC[]);;
let SOURCE_DEPTH_BIND_EQUAL = prove
 (`!x:source_error+A. !k:A->source_error+B. !k':A->source_error+B.
   (!a. x=INR a ==> k' a=k a) ==> source_bind x k'=source_bind x k`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_UNARY_SHIFT = new_definition
 `source_unaryShift(f:num->kexpr->source_error+kexpr) <=> !p d e. p<=d /\ source_frame d e ==>
   f(SUC d)(source_depthShift p e)=source_depthMap(source_depthShift p)(f d e)`;;
let SOURCE_BINARY_SHIFT = new_definition
 `source_binaryShift(f:num->kexpr->kexpr->source_error+bool) <=> !p d a b.
   p<=d /\ source_frame d a /\ source_frame d b ==>
   f(SUC d)(source_depthShift p a)(source_depthShift p b)=f d a b`;;
let SOURCE_UNARY_FRAMES = new_definition
 `source_unaryFrames(f:num->kexpr->source_error+kexpr) <=> !d e v.
   source_frame d e /\ f d e=INR v ==> source_frame d v`;;
let SOURCE_CALLS_SHIFT = new_definition
 `source_callsShift env r <=>
   (!cheap. source_unaryShift(source_call_whnfcore r cheap env)) /\
   source_unaryShift(source_call_whnf r env) /\ source_unaryShift(source_call_infer r env) /\
   source_binaryShift(source_call_defeq r env) /\ source_binaryShift(source_call_defeqe r env) /\
   source_unaryShift(source_call_inferio r env)`;;
let SOURCE_CALLS_FRAMES = new_definition
 `source_callsFrames env r <=>
   (!cheap. source_unaryFrames(source_call_whnfcore r cheap env)) /\
   source_unaryFrames(source_call_whnf r env) /\ source_unaryFrames(source_call_infer r env) /\
   source_unaryFrames(source_call_inferio r env)`;;
let SOURCE_IO_VIEW_SHIFT = prove
 (`!env r. source_callsShift env r ==> source_callsShift env(source_ioView r)`,
  REWRITE_TAC[SOURCE_CALLS_SHIFT;SOURCE_IO_VIEW;SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;
   SOURCE_CALL_INFER;SOURCE_CALL_DEFEQ;SOURCE_CALL_DEFEQE;SOURCE_CALL_INFERIO] THEN MESON_TAC[]);;
let SOURCE_IO_VIEW_FRAMES = prove
 (`!env r. source_callsFrames env r ==> source_callsFrames env(source_ioView r)`,
  REWRITE_TAC[SOURCE_CALLS_FRAMES;SOURCE_IO_VIEW;SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;
   SOURCE_CALL_INFER;SOURCE_CALL_INFERIO] THEN MESON_TAC[]);;
let SOURCE_KNOT_ZERO_SHIFT_FRAMES = prove
 (`!env mode. source_callsShift env(source_pureKnot mode 0) /\ source_callsFrames env(source_pureKnot mode 0)`,
  REWRITE_TAC[SOURCE_CALLS_SHIFT;SOURCE_CALLS_FRAMES;SOURCE_UNARY_SHIFT;SOURCE_BINARY_SHIFT;SOURCE_UNARY_FRAMES;
   SOURCE_PURE_KNOT;SOURCE_CORE_KNOT;SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;SOURCE_CALL_INFER;SOURCE_CALL_DEFEQ;
   SOURCE_CALL_DEFEQE;SOURCE_CALL_INFERIO;SOURCE_FAIL;SOURCE_DEPTH_MAP;distinctness "sum"]);;
let SOURCE_CALLS_WHNF_GAP = prove
 (`!env r. source_callsShift env r /\ source_callsFrames env r ==>
   !p d e v. p<d /\ source_depthGap p e /\ source_frame d e /\ source_call_whnf r env d e=INR v ==>
   source_depthGap p v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CALLS_SHIFT;SOURCE_CALLS_FRAMES;SOURCE_UNARY_SHIFT;SOURCE_UNARY_FRAMES] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)(SPEC `d:num` num_CASES) THEN
  REWRITE_TAC[LT;LT_SUC_LE] THEN STRIP_TAC THEN
  MP_TAC(SPEC `source_call_whnf r env` SOURCE_DEPTH_GAP_UNARY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`p:num`;`n:num`;`e:kexpr`;`v:kexpr`]) THEN ASM_REWRITE_TAC[]);;
let source_shift_calls_theorems = [
 "SOURCE_DEPTH_BIND_MAP",SOURCE_DEPTH_BIND_MAP;
 "SOURCE_DEPTH_BIND_SAME",SOURCE_DEPTH_BIND_SAME;
 "SOURCE_DEPTH_BIND_EQUAL",SOURCE_DEPTH_BIND_EQUAL;
 "SOURCE_IO_VIEW_SHIFT",SOURCE_IO_VIEW_SHIFT;
 "SOURCE_IO_VIEW_FRAMES",SOURCE_IO_VIEW_FRAMES;
 "SOURCE_KNOT_ZERO_SHIFT_FRAMES",SOURCE_KNOT_ZERO_SHIFT_FRAMES;
 "SOURCE_CALLS_WHNF_GAP",SOURCE_CALLS_WHNF_GAP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT CALLS VERIFIED] %s\n%!" name)source_shift_calls_theorems;;
