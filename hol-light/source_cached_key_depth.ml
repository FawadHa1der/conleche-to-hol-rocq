(* A key framed at one depth is framed at every depth at which it is
   WScoped. Existing structural knot transport therefore supplies the
   depth-universal memo witness for actual framed calls. This is not a
   claim that arbitrary WScoped syntax is bound-variable closed. *)
open Con_leche;;
open Source_syntax;;
open Source_depth_shift;;
open Source_depth_gap;;
open Source_shift_calls;;
open Source_structural_knot;;
open Source_knot;;
open Source_inference;;
let SOURCE_CACHED_KEY_FRAME = prove
 (`!d d' e. source_frame d e /\ source_wscoped d' e ==> source_frame d' e`,
  REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[]);;
let SOURCE_CACHED_KEY_FRAME_MONO = prove
 (`!d d' e. d<=d' /\ source_frame d e ==> source_frame d' e`,
  REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[SOURCE_WSCOPED_MONO]);;
let SOURCE_CACHED_KEY_SHIFT_SELF = prove
 (`!d e. source_frame d e ==> source_depthShift d e=e`,
  MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE;SOURCE_DEPTH_SHIFT_SELF]);;
let SOURCE_CACHED_UNARY_DEPTH_SUC = prove
 (`!f:num->kexpr->source_error+kexpr. !d e.
   source_unaryShift f /\ source_unaryFrames f /\ source_frame d e ==>
   f(SUC d)e=f d e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_depthShift d e=e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_KEY_SHIFT_SELF];ALL_TAC] THEN
  SUBGOAL_THEN `(f:num->kexpr->source_error+kexpr)(SUC d)e=
    source_depthMap(source_depthShift d)(f d e)` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_UNARY_SHIFT;LE_REFL];ALL_TAC] THEN
  STRUCT_CASES_THEN ASSUME_TAC (ISPEC `(f:num->kexpr->source_error+kexpr)d e`(cases "sum")) THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_UNARY_FRAMES;SOURCE_CACHED_KEY_SHIFT_SELF]);;
let SOURCE_CACHED_BINARY_DEPTH_SUC = prove
 (`!f:num->kexpr->kexpr->source_error+bool. !d a b.
   source_binaryShift f /\ source_frame d a /\ source_frame d b ==>
   f(SUC d)a b=f d a b`,
  MESON_TAC[SOURCE_BINARY_SHIFT;SOURCE_CACHED_KEY_SHIFT_SELF;LE_REFL]);;
let SOURCE_CACHED_UNARY_DEPTH_ADD = prove
 (`!n:num. !f:num->kexpr->source_error+kexpr. !d e.
   source_unaryShift f /\ source_unaryFrames f /\ source_frame d e ==>
   f(d+n)e=f d e`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_CACHED_UNARY_DEPTH_SUC;
    SOURCE_CACHED_KEY_FRAME_MONO;ARITH_RULE `d<=d+n`]);;
let SOURCE_CACHED_BINARY_DEPTH_ADD = prove
 (`!n:num. !f:num->kexpr->kexpr->source_error+bool. !d a b.
   source_binaryShift f /\ source_frame d a /\ source_frame d b ==>
   f(d+n)a b=f d a b`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_CACHED_BINARY_DEPTH_SUC;
    SOURCE_CACHED_KEY_FRAME_MONO;ARITH_RULE `d<=d+n`]);;
let SOURCE_CACHED_UNARY_DEPTH = prove
 (`!f:num->kexpr->source_error+kexpr. !d d' e.
   source_unaryShift f /\ source_unaryFrames f /\
   source_frame d e /\ source_wscoped d' e ==> f d' e=f d e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d' e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_KEY_FRAME];ALL_TAC] THEN
  ASM_CASES_TAC `d<=d'` THEN
  ASM_MESON_TAC[SOURCE_CACHED_UNARY_DEPTH_ADD;
    ARITH_RULE `d<=d' ==> d'=d+(d'-d)`;
    ARITH_RULE `~(d<=d') ==> d=d'+(d-d')`]);;
let SOURCE_CACHED_BINARY_DEPTH = prove
 (`!f:num->kexpr->kexpr->source_error+bool. !d d' a b.
   source_binaryShift f /\ source_frame d a /\ source_frame d b /\
   source_wscoped d' a /\ source_wscoped d' b ==> f d' a b=f d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d' a /\ source_frame d' b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_KEY_FRAME];ALL_TAC] THEN
  ASM_CASES_TAC `d<=d'` THEN
  ASM_MESON_TAC[SOURCE_CACHED_BINARY_DEPTH_ADD;
    ARITH_RULE `d<=d' ==> d'=d+(d'-d)`;
    ARITH_RULE `~(d<=d') ==> d=d'+(d-d')`]);;
let SOURCE_CACHED_KNOT_UNARY_DEPTH = prove
 (`!fuel mode env d d' e.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_frame d e /\ source_wscoped d' e ==>
   (!cheap. source_call_whnfcore(source_pureKnot mode fuel)cheap env d' e=
      source_call_whnfcore(source_pureKnot mode fuel)cheap env d e) /\
   source_call_whnf(source_pureKnot mode fuel)env d' e=
      source_call_whnf(source_pureKnot mode fuel)env d e /\
   source_call_infer(source_pureKnot mode fuel)env d' e=
      source_call_infer(source_pureKnot mode fuel)env d e /\
   source_call_inferio(source_pureKnot mode fuel)env d' e=
      source_call_inferio(source_pureKnot mode fuel)env d e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callsShift env(source_pureKnot mode fuel) /\
    source_callsFrames env(source_pureKnot mode fuel)` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRUCTURAL_KNOT_SHIFT;SOURCE_STRUCTURAL_KNOT_FRAMES];
    REWRITE_TAC[SOURCE_CALLS_SHIFT;SOURCE_CALLS_FRAMES] THEN
    ASM_MESON_TAC[SOURCE_CACHED_UNARY_DEPTH]]);;
let SOURCE_CACHED_KNOT_BINARY_DEPTH = prove
 (`!fuel mode env d d' a b.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_frame d a /\ source_frame d b /\
   source_wscoped d' a /\ source_wscoped d' b ==>
   source_call_defeq(source_pureKnot mode fuel)env d' a b=
      source_call_defeq(source_pureKnot mode fuel)env d a b /\
   source_call_defeqe(source_pureKnot mode fuel)env d' a b=
      source_call_defeqe(source_pureKnot mode fuel)env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callsShift env(source_pureKnot mode fuel)` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRUCTURAL_KNOT_SHIFT];
    REWRITE_TAC[SOURCE_CALLS_SHIFT] THEN ASM_MESON_TAC[SOURCE_CACHED_BINARY_DEPTH]]);;
let source_cached_key_depth_theorems=[
 "SOURCE_CACHED_KEY_FRAME",SOURCE_CACHED_KEY_FRAME;
 "SOURCE_CACHED_KEY_FRAME_MONO",SOURCE_CACHED_KEY_FRAME_MONO;
 "SOURCE_CACHED_KEY_SHIFT_SELF",SOURCE_CACHED_KEY_SHIFT_SELF;
 "SOURCE_CACHED_UNARY_DEPTH_SUC",SOURCE_CACHED_UNARY_DEPTH_SUC;
 "SOURCE_CACHED_BINARY_DEPTH_SUC",SOURCE_CACHED_BINARY_DEPTH_SUC;
 "SOURCE_CACHED_UNARY_DEPTH_ADD",SOURCE_CACHED_UNARY_DEPTH_ADD;
 "SOURCE_CACHED_BINARY_DEPTH_ADD",SOURCE_CACHED_BINARY_DEPTH_ADD;
 "SOURCE_CACHED_UNARY_DEPTH",SOURCE_CACHED_UNARY_DEPTH;
 "SOURCE_CACHED_BINARY_DEPTH",SOURCE_CACHED_BINARY_DEPTH;
 "SOURCE_CACHED_KNOT_UNARY_DEPTH",SOURCE_CACHED_KNOT_UNARY_DEPTH;
 "SOURCE_CACHED_KNOT_BINARY_DEPTH",SOURCE_CACHED_KNOT_BINARY_DEPTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED KEY DEPTH VERIFIED] %s\n%!" name)source_cached_key_depth_theorems;;
