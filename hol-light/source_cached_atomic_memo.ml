(* Actual memo hit/miss composition for the nonrecursive constant leaf.
   This is a concrete part of coreKnotI's inference slots: its recursive
   record is unrestricted and disappears from the pure conclusion. *)
open Con_leche;;
open Source_inference;;
open Source_syntax;;
open Source_cached_calls;;
open Source_cached_inference_body;;
open Source_cached_leaf_refinement;;
open Source_cached_memo_wrappers;;
open Source_cached_memo_lanes;;
open Source_cached_invariant;;
open Source_knot;;
let SOURCE_CACHED_MEMO_CONST_INFER = prove
 (`!mode env fe r d n us st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedOK mode env st /\ source_frame d(EConst n us) /\
   source_cachedMemoUnary SourceMemoInfer(source_cachedInferBody r fe)d(EConst n us)st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel. source_call_infer(source_pureKnot mode fuel)env d(EConst n us)=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;
   `source_cachedInferBody r fe`;`d:num`;`EConst n us`;`st:source_cached_state`;
   `value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_MEMO_UNARY_FROM_BODY) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_cachedOK mode env after /\
      (!full pure.source_inferBody full pure env d(EConst n us)=INR answer)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_CONST_CORRECT];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY];
    MESON_TAC[]]);;
let SOURCE_CACHED_MEMO_CONST_IO = prove
 (`!mode env fe r d n us st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedOK mode env st /\ source_frame d(EConst n us) /\
   source_cachedMemoUnary SourceMemoIO
    (source_cachedInferIOBody(source_cachedIOView r)fe)d(EConst n us)st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel. source_call_inferio(source_pureKnot mode fuel)env d(EConst n us)=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SourceMemoIO`;`mode:source_mode`;`env:kenv`;
   `source_cachedInferIOBody(source_cachedIOView r)fe`;`d:num`;`EConst n us`;
   `st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
   SOURCE_CACHED_MEMO_UNARY_FROM_BODY) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY] THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_cachedOK mode env after /\
      (!full pure.source_inferBody full pure env d(EConst n us)=INR answer)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_CONST_CORRECT];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY];
    MESON_TAC[]]);;
let source_cached_atomic_memo_theorems=[
 "SOURCE_CACHED_MEMO_CONST_INFER",SOURCE_CACHED_MEMO_CONST_INFER;
 "SOURCE_CACHED_MEMO_CONST_IO",SOURCE_CACHED_MEMO_CONST_IO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED ATOMIC MEMO VERIFIED] %s\n%!" name)source_cached_atomic_memo_theorems;;
