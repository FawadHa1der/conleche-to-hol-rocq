(* Exact observational congruence for the actual cached core bodies.
   Every theorem compares complete StateT results, including errors and
   returned cache states. The recursive callbacks are the same concrete
   input record on both sides; no simulation predicate is assumed. *)
open Con_leche;;
open Source_indexed_env;;
open Source_cached_index_congruence;;
open Source_cached_shape_congruence;;
open Source_cached_core_loop;;
open Source_cached_core_spine;;
open Source_cached_delta_loops;;
open Source_cached_delta_step;;
open Source_cached_equality_body;;
open Source_cached_inference_body;;
open Source_cached_iota_fire;;
open Source_cached_iota_run;;
open Source_cached_iota_selected;;
open Source_cached_leaf_refinement;;
open Source_cached_major_rescue;;
open Source_cached_native_reduction;;
open Source_cached_projection_reduction;;
open Source_cached_proposition_equality;;
open Source_cached_structural_equality;;
open Source_cached_whnf_loop;;
let SOURCE_CACHED_READ_EQ = new_definition
 `source_cachedReadEq left right <=>
   (!n.source_indexedFind left n=source_indexedFind right n) /\
   (!n.source_indexedFindTable left n=source_indexedFindTable right n)`;;
let source_cached_congr_keep =
 DISCH_THEN(fun fact->STRIP_ASSUME_TAC(REWRITE_RULE[GSYM FUN_EQ_THM]fact));;
let source_cached_congr_assume th =
 MP_TAC(ISPECL[`left:source_indexed_env`;`right:source_indexed_env`]th) THEN
 ASM_REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN source_cached_congr_keep;;
let source_cached_congr_leaves_tac =
 SUBGOAL_THEN `!n i.source_indexedFindProj left n i=source_indexedFindProj right n i`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[SOURCE_INDEXED_FIND_PROJ];ALL_TAC] THEN
 EVERY(List.map source_cached_congr_assume
  [SOURCE_INDEXED_LITERAL_CONGRUENCE;SOURCE_CACHED_STORED_READ_CONGRUENCE;
   SOURCE_INDEXED_SIMPLE_READ_CONGRUENCE;SOURCE_INDEXED_PROJECTION_READ_CONGRUENCE;
   SOURCE_INDEXED_FAST_PROOF_CONGRUENCE]);;
let SOURCE_CACHED_PROJ_LIT_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d e.source_cachedProjLit r left d e=
    source_cachedProjLit r right d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PROJ_LIT]);;
let SOURCE_CACHED_REDUCE_PROJECTION_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d sn i c.source_cachedReduceProjection mode r left d sn i c=
    source_cachedReduceProjection mode r right d sn i c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_PROJ_LIT_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_REDUCE_PROJECTION]);;
let SOURCE_CACHED_IOTA_ARITY_OK_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !e.source_cachedIotaArityOk left e=
    source_cachedIotaArityOk right e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_IOTA_ARITY_OK]);;
let SOURCE_CACHED_FIRE_TYPED_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d cj usj mI rP cnP margs idx.source_cachedFireTyped r left d cj usj mI rP cnP margs idx=
    source_cachedFireTyped r right d cj usj mI rP cnP margs idx`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_FIRE_TYPED]);;
let SOURCE_CACHED_FIRE_CHECK_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d cv mI rP rl cvj cj us usj args margs.source_cachedFireCheck mode r left d cv mI rP rl cvj cj us usj args margs=
    source_cachedFireCheck mode r right d cv mI rP rl cvj cj us usj args margs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_FIRE_TYPED_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_FIRE_CHECK]);;
let SOURCE_CACHED_IOTA_SELECTED_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d c cv mI rP rl cj cvj us usj args margs.source_cachedIotaSelected mode r left d c cv mI rP rl cj cvj us usj args margs=
    source_cachedIotaSelected mode r right d c cv mI rP rl cj cvj us usj args margs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_FIRE_CHECK_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_IOTA_SELECTED]);;
let SOURCE_CACHED_IOTA_PREPARED_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d c cv mI rP rules us args major.source_cachedIotaPrepared mode r left d c cv mI rP rules us args major=
    source_cachedIotaPrepared mode r right d c cv mI rP rules us args major`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_IOTA_SELECTED_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_IOTA_PREPARED]);;
let SOURCE_CACHED_LIT_MAJOR_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d e.source_cachedLitMajor r left d e=
    source_cachedLitMajor r right d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_LIT_MAJOR]);;
let SOURCE_CACHED_MAJOR_AFTER_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d branch rl cvj cnP tn cvT caps major tm.source_cachedMajorAfter mode r left d branch rl cvj cnP tn cvT caps major tm=
    source_cachedMajorAfter mode r right d branch rl cvj cnP tn cvT caps major tm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_MAJOR_AFTER]);;
let SOURCE_CACHED_MAJOR_TYPED_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d branch rl cvj cnP tn cvT caps major.source_cachedMajorTyped mode r left d branch rl cvj cnP tn cvT caps major=
    source_cachedMajorTyped mode r right d branch rl cvj cnP tn cvT caps major`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_MAJOR_AFTER_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_MAJOR_TYPED]);;
let SOURCE_CACHED_MAJOR_TO_CTOR_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r drecNamerules major.source_cachedMajorToCtor mode r left drecNamerules major=
    source_cachedMajorToCtor mode r right drecNamerules major`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_MAJOR_TYPED_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_MAJOR_TO_CTOR]);;
let SOURCE_CACHED_PREPARE_MAJOR_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d recName rules major.source_cachedPrepareMajor mode r left d recName rules major=
    source_cachedPrepareMajor mode r right d recName rules major`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_LIT_MAJOR_VIEW_CONGRUENCE;SOURCE_CACHED_MAJOR_TO_CTOR_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PREPARE_MAJOR]);;
let SOURCE_CACHED_RUN_IOTA_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d e.source_cachedRunIota mode r left d e=
    source_cachedRunIota mode r right d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_IOTA_PREPARED_VIEW_CONGRUENCE;SOURCE_CACHED_PREPARE_MAJOR_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_RUN_IOTA]);;
let SOURCE_CACHED_WHNF_APP_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !args mode r d v.source_cachedWhnfApp args mode r left d v=
    source_cachedWhnfApp args mode r right d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_IOTA_ARITY_OK_VIEW_CONGRUENCE;SOURCE_CACHED_RUN_IOTA_VIEW_CONGRUENCE]) THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM FUN_EQ_THM]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_WHNF_APP]);;
let SOURCE_CACHED_CORE_STEP_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r cheap d e.source_cachedCoreStep mode r left cheap d e=
    source_cachedCoreStep mode r right cheap d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_REDUCE_PROJECTION_VIEW_CONGRUENCE;SOURCE_CACHED_WHNF_APP_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_CORE_STEP]);;
let SOURCE_CACHED_CORE_LOOP_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !n mode r cheap d e.source_cachedCoreLoop n mode r left cheap d e=
    source_cachedCoreLoop n mode r right cheap d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_CORE_STEP_VIEW_CONGRUENCE]) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM FUN_EQ_THM]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_CORE_LOOP]);;
let SOURCE_CACHED_CORE_BODY_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r cheap d e.source_cachedCoreBody mode r left cheap d e=
    source_cachedCoreBody mode r right cheap d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_CORE_LOOP_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_CORE_BODY]);;
let SOURCE_CACHED_REDUCE_NAT_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d e.source_cachedReduceNat r left d e=
    source_cachedReduceNat r right d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_REDUCE_NAT]);;
let SOURCE_CACHED_UNFOLD_DEFINITION_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !e.source_cachedUnfoldDefinition left e=
    source_cachedUnfoldDefinition right e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNFOLD_DEFINITION]);;
let SOURCE_CACHED_WHNF_STEP_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d k e.source_cachedWhnfStep r left d k e=
    source_cachedWhnfStep r right d k e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_REDUCE_NAT_VIEW_CONGRUENCE;SOURCE_CACHED_UNFOLD_DEFINITION_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_WHNF_STEP]);;
let SOURCE_CACHED_WHNF_LOOP_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !n r d e.source_cachedWhnfLoop n r left d e=
    source_cachedWhnfLoop n r right d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_WHNF_STEP_VIEW_CONGRUENCE]) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM FUN_EQ_THM]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_WHNF_LOOP]);;
let SOURCE_CACHED_WHNF_BODY_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d e.source_cachedWhnfBody r left d e=
    source_cachedWhnfBody r right d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_WHNF_LOOP_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_WHNF_BODY]);;
let SOURCE_CACHED_INDEXED_STRUCT_LIKE_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !cn sn i nArgs.source_cachedIndexedStructLike left cn sn i nArgs=
    source_cachedIndexedStructLike right cn sn i nArgs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_INDEXED_STRUCT_LIKE]);;
let SOURCE_CACHED_PROJECTION_MISS_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !cn sn i nArgs.source_cachedProjectionMiss left cn sn i nArgs=
    source_cachedProjectionMiss right cn sn i nArgs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_INDEXED_STRUCT_LIKE_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PROJECTION_MISS]);;
let SOURCE_CACHED_INFER_PROJECTION_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !sn i pe te.source_cachedInferProjection left sn i pe te=
    source_cachedInferProjection right sn i pe te`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_PROJECTION_MISS_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_INFER_PROJECTION]);;
let SOURCE_CACHED_INFER_BODY_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d e.source_cachedInferBody r left d e=
    source_cachedInferBody r right d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_INFER_PROJECTION_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_INFER_BODY]);;
let SOURCE_CACHED_INFER_IO_BODY_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d e.source_cachedInferIOBody r left d e=
    source_cachedInferIOBody r right d e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_INFER_BODY_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY]);;
let SOURCE_CACHED_DELTA_BOTH_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d a b.source_cachedDeltaBoth mode r left d a b=
    source_cachedDeltaBoth mode r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_UNFOLD_DEFINITION_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_DELTA_BOTH]);;
let SOURCE_CACHED_DELTA_LEFT_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d a b.source_cachedDeltaLeft mode r left d a b=
    source_cachedDeltaLeft mode r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_UNFOLD_DEFINITION_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_DELTA_LEFT]);;
let SOURCE_CACHED_DELTA_RIGHT_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d a b.source_cachedDeltaRight mode r left d a b=
    source_cachedDeltaRight mode r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_UNFOLD_DEFINITION_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_DELTA_RIGHT]);;
let SOURCE_CACHED_LAZY_DELTA_STEP_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d a b.source_cachedLazyDeltaStep mode r left d a b=
    source_cachedLazyDeltaStep mode r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_DELTA_BOTH_VIEW_CONGRUENCE;SOURCE_CACHED_DELTA_LEFT_VIEW_CONGRUENCE;SOURCE_CACHED_DELTA_RIGHT_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_STEP]);;
let SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !n mode r d sn i a b.source_cachedLazyDeltaProjReduction n mode r left d sn i a b=
    source_cachedLazyDeltaProjReduction n mode r right d sn i a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_LAZY_DELTA_STEP_VIEW_CONGRUENCE;SOURCE_CACHED_REDUCE_PROJECTION_VIEW_CONGRUENCE]) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM FUN_EQ_THM]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION]);;
let SOURCE_CACHED_DEFEQ_PROJ_PAIR_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d a b.source_cachedDefeqProjPair mode r left d a b=
    source_cachedDefeqProjPair mode r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_DEFEQ_PROJ_PAIR]);;
let SOURCE_CACHED_STRUCT_ETA_WITH_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d a b wtb.source_cachedStructEtaWith r left d a b wtb=
    source_cachedStructEtaWith r right d a b wtb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_STRUCT_ETA_WITH]);;
let SOURCE_CACHED_STRUCT_ETA_CERT_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d a b.source_cachedStructEtaCert r left d a b=
    source_cachedStructEtaCert r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_STRUCT_ETA_WITH_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_STRUCT_ETA_CERT]);;
let SOURCE_CACHED_STRUCT_UNIT_CERT_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d a b.source_cachedStructUnitCert r left d a b=
    source_cachedStructUnitCert r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_STRUCT_UNIT_CERT]);;
let SOURCE_CACHED_STUCK_IRREL_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d a b.source_cachedStuckIrrel r left d a b=
    source_cachedStuckIrrel r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_STRUCT_ETA_CERT_VIEW_CONGRUENCE;SOURCE_CACHED_STRUCT_UNIT_CERT_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_STUCK_IRREL]);;
let SOURCE_CACHED_DEFEQ_STUCK_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d a b.source_cachedDefeqStuck mode r left d a b=
    source_cachedDefeqStuck mode r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_STUCK_IRREL_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_DEFEQ_STUCK]);;
let SOURCE_CACHED_LAZY_DELTA_REDUCTION_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !n mode r d a b.source_cachedLazyDeltaReduction n mode r left d a b=
    source_cachedLazyDeltaReduction n mode r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_LAZY_DELTA_STEP_VIEW_CONGRUENCE;SOURCE_CACHED_REDUCE_NAT_VIEW_CONGRUENCE]) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM FUN_EQ_THM]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_REDUCTION]);;
let SOURCE_CACHED_PROP_IRREL_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !r d a b.source_cachedPropIrrel r left d a b=
    source_cachedPropIrrel r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PROP_IRREL]);;
let SOURCE_CACHED_DEFEQ_BODY_VIEW_CONGRUENCE = prove
 (`!left right.source_cachedReadEq left right ==>
   !mode r d a b.source_cachedDefeqBody mode r left d a b=
    source_cachedDefeqBody mode r right d a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_READ_EQ] THEN STRIP_TAC THEN
  source_cached_congr_leaves_tac THEN
  EVERY(List.map source_cached_congr_assume
   [SOURCE_CACHED_DEFEQ_PROJ_PAIR_VIEW_CONGRUENCE;SOURCE_CACHED_DEFEQ_STUCK_VIEW_CONGRUENCE;SOURCE_CACHED_LAZY_DELTA_REDUCTION_VIEW_CONGRUENCE;SOURCE_CACHED_PROP_IRREL_VIEW_CONGRUENCE]) THEN
  REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_DEFEQ_BODY]);;
let source_cached_core_congruence_theorems=[
 "SOURCE_CACHED_PROJ_LIT_VIEW_CONGRUENCE",SOURCE_CACHED_PROJ_LIT_VIEW_CONGRUENCE;
 "SOURCE_CACHED_REDUCE_PROJECTION_VIEW_CONGRUENCE",SOURCE_CACHED_REDUCE_PROJECTION_VIEW_CONGRUENCE;
 "SOURCE_CACHED_IOTA_ARITY_OK_VIEW_CONGRUENCE",SOURCE_CACHED_IOTA_ARITY_OK_VIEW_CONGRUENCE;
 "SOURCE_CACHED_FIRE_TYPED_VIEW_CONGRUENCE",SOURCE_CACHED_FIRE_TYPED_VIEW_CONGRUENCE;
 "SOURCE_CACHED_FIRE_CHECK_VIEW_CONGRUENCE",SOURCE_CACHED_FIRE_CHECK_VIEW_CONGRUENCE;
 "SOURCE_CACHED_IOTA_SELECTED_VIEW_CONGRUENCE",SOURCE_CACHED_IOTA_SELECTED_VIEW_CONGRUENCE;
 "SOURCE_CACHED_IOTA_PREPARED_VIEW_CONGRUENCE",SOURCE_CACHED_IOTA_PREPARED_VIEW_CONGRUENCE;
 "SOURCE_CACHED_LIT_MAJOR_VIEW_CONGRUENCE",SOURCE_CACHED_LIT_MAJOR_VIEW_CONGRUENCE;
 "SOURCE_CACHED_MAJOR_AFTER_VIEW_CONGRUENCE",SOURCE_CACHED_MAJOR_AFTER_VIEW_CONGRUENCE;
 "SOURCE_CACHED_MAJOR_TYPED_VIEW_CONGRUENCE",SOURCE_CACHED_MAJOR_TYPED_VIEW_CONGRUENCE;
 "SOURCE_CACHED_MAJOR_TO_CTOR_VIEW_CONGRUENCE",SOURCE_CACHED_MAJOR_TO_CTOR_VIEW_CONGRUENCE;
 "SOURCE_CACHED_PREPARE_MAJOR_VIEW_CONGRUENCE",SOURCE_CACHED_PREPARE_MAJOR_VIEW_CONGRUENCE;
 "SOURCE_CACHED_RUN_IOTA_VIEW_CONGRUENCE",SOURCE_CACHED_RUN_IOTA_VIEW_CONGRUENCE;
 "SOURCE_CACHED_WHNF_APP_VIEW_CONGRUENCE",SOURCE_CACHED_WHNF_APP_VIEW_CONGRUENCE;
 "SOURCE_CACHED_CORE_STEP_VIEW_CONGRUENCE",SOURCE_CACHED_CORE_STEP_VIEW_CONGRUENCE;
 "SOURCE_CACHED_CORE_LOOP_VIEW_CONGRUENCE",SOURCE_CACHED_CORE_LOOP_VIEW_CONGRUENCE;
 "SOURCE_CACHED_CORE_BODY_VIEW_CONGRUENCE",SOURCE_CACHED_CORE_BODY_VIEW_CONGRUENCE;
 "SOURCE_CACHED_REDUCE_NAT_VIEW_CONGRUENCE",SOURCE_CACHED_REDUCE_NAT_VIEW_CONGRUENCE;
 "SOURCE_CACHED_UNFOLD_DEFINITION_VIEW_CONGRUENCE",SOURCE_CACHED_UNFOLD_DEFINITION_VIEW_CONGRUENCE;
 "SOURCE_CACHED_WHNF_STEP_VIEW_CONGRUENCE",SOURCE_CACHED_WHNF_STEP_VIEW_CONGRUENCE;
 "SOURCE_CACHED_WHNF_LOOP_VIEW_CONGRUENCE",SOURCE_CACHED_WHNF_LOOP_VIEW_CONGRUENCE;
 "SOURCE_CACHED_WHNF_BODY_VIEW_CONGRUENCE",SOURCE_CACHED_WHNF_BODY_VIEW_CONGRUENCE;
 "SOURCE_CACHED_INDEXED_STRUCT_LIKE_VIEW_CONGRUENCE",SOURCE_CACHED_INDEXED_STRUCT_LIKE_VIEW_CONGRUENCE;
 "SOURCE_CACHED_PROJECTION_MISS_VIEW_CONGRUENCE",SOURCE_CACHED_PROJECTION_MISS_VIEW_CONGRUENCE;
 "SOURCE_CACHED_INFER_PROJECTION_VIEW_CONGRUENCE",SOURCE_CACHED_INFER_PROJECTION_VIEW_CONGRUENCE;
 "SOURCE_CACHED_INFER_BODY_VIEW_CONGRUENCE",SOURCE_CACHED_INFER_BODY_VIEW_CONGRUENCE;
 "SOURCE_CACHED_INFER_IO_BODY_VIEW_CONGRUENCE",SOURCE_CACHED_INFER_IO_BODY_VIEW_CONGRUENCE;
 "SOURCE_CACHED_DELTA_BOTH_VIEW_CONGRUENCE",SOURCE_CACHED_DELTA_BOTH_VIEW_CONGRUENCE;
 "SOURCE_CACHED_DELTA_LEFT_VIEW_CONGRUENCE",SOURCE_CACHED_DELTA_LEFT_VIEW_CONGRUENCE;
 "SOURCE_CACHED_DELTA_RIGHT_VIEW_CONGRUENCE",SOURCE_CACHED_DELTA_RIGHT_VIEW_CONGRUENCE;
 "SOURCE_CACHED_LAZY_DELTA_STEP_VIEW_CONGRUENCE",SOURCE_CACHED_LAZY_DELTA_STEP_VIEW_CONGRUENCE;
 "SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION_VIEW_CONGRUENCE",SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION_VIEW_CONGRUENCE;
 "SOURCE_CACHED_DEFEQ_PROJ_PAIR_VIEW_CONGRUENCE",SOURCE_CACHED_DEFEQ_PROJ_PAIR_VIEW_CONGRUENCE;
 "SOURCE_CACHED_STRUCT_ETA_WITH_VIEW_CONGRUENCE",SOURCE_CACHED_STRUCT_ETA_WITH_VIEW_CONGRUENCE;
 "SOURCE_CACHED_STRUCT_ETA_CERT_VIEW_CONGRUENCE",SOURCE_CACHED_STRUCT_ETA_CERT_VIEW_CONGRUENCE;
 "SOURCE_CACHED_STRUCT_UNIT_CERT_VIEW_CONGRUENCE",SOURCE_CACHED_STRUCT_UNIT_CERT_VIEW_CONGRUENCE;
 "SOURCE_CACHED_STUCK_IRREL_VIEW_CONGRUENCE",SOURCE_CACHED_STUCK_IRREL_VIEW_CONGRUENCE;
 "SOURCE_CACHED_DEFEQ_STUCK_VIEW_CONGRUENCE",SOURCE_CACHED_DEFEQ_STUCK_VIEW_CONGRUENCE;
 "SOURCE_CACHED_LAZY_DELTA_REDUCTION_VIEW_CONGRUENCE",SOURCE_CACHED_LAZY_DELTA_REDUCTION_VIEW_CONGRUENCE;
 "SOURCE_CACHED_PROP_IRREL_VIEW_CONGRUENCE",SOURCE_CACHED_PROP_IRREL_VIEW_CONGRUENCE;
 "SOURCE_CACHED_DEFEQ_BODY_VIEW_CONGRUENCE",SOURCE_CACHED_DEFEQ_BODY_VIEW_CONGRUENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED CORE CONGRUENCE VERIFIED] %s\n%!" name)source_cached_core_congruence_theorems;;
