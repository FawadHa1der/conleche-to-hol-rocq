(* Literal major preparation retains the source's Nat support test and
   string-constructor weak-head call under annotated depth transport. *)
open Con_leche;;
open Source_literal_ops;;
open Source_shift_literal;;
open Source_shift_calls;;
let SOURCE_DEPTH_IS_STRING = prove
 (`!e p. source_isStrLit(source_depthShift p e)=source_isStrLit e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_IS_STR_LIT] THEN TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_MAJOR_LITERAL_FRAME = prove
 (`!env r d e v. source_callsFrames env r /\ source_frame d e /\ source_litMajorToCtor r env d e=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_LIT_MAJOR_TO_CTOR;injectivity "sum"] THEN TRY(MESON_TAC[] THEN NO_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `a:kliteral`(cases "kliteral")) THEN
  REWRITE_TAC[SOURCE_MAJOR_LITERAL;SOURCE_LIT_TO_CTOR_IF_NAT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_CLOSED_FRAME;SOURCE_NAT_CTOR_CLOSED;SOURCE_STR_CTOR_CLOSED]);;
let SOURCE_DEPTH_MAJOR_LITERAL = prove
 (`!env r p d e. source_callsShift env r /\ p<=d /\ source_frame d e ==>
   source_litMajorToCtor r env(SUC d)(source_depthShift p e)=source_depthMap(source_depthShift p)(source_litMajorToCtor r env d e)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_LIT_MAJOR_TO_CTOR;SOURCE_DEPTH_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP] THEN NO_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `a:kliteral`(cases "kliteral")) THEN
  REWRITE_TAC[SOURCE_MAJOR_LITERAL;SOURCE_LIT_TO_CTOR_IF_NAT] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_NAT_CTOR;SOURCE_DEPTH_SHIFT] THEN
  MP_TAC(SPECL[`p:num`;`d:num`;`strLitToConstructor a'`] (REWRITE_RULE[SOURCE_UNARY_SHIFT]
   (CONJUNCT1(CONJUNCT2(REWRITE_RULE[SOURCE_CALLS_SHIFT](ASSUME `source_callsShift env r`)))))) THEN
  REWRITE_TAC[SOURCE_DEPTH_STR_CTOR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN REWRITE_TAC[SOURCE_STR_CTOR_CLOSED]);;
let source_shift_major_literal_theorems=[
 "SOURCE_DEPTH_IS_STRING",SOURCE_DEPTH_IS_STRING;
 "SOURCE_MAJOR_LITERAL_FRAME",SOURCE_MAJOR_LITERAL_FRAME;
 "SOURCE_DEPTH_MAJOR_LITERAL",SOURCE_DEPTH_MAJOR_LITERAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT MAJOR LITERAL VERIFIED] %s\n%!" name)source_shift_major_literal_theorems;;
