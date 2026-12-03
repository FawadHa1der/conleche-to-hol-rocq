(* Concrete ordinary axiom, basis and quotient installation. The result
   relation retains the common ordered constants/tables and final cache.
   No denotational validity, fresh-name or semantic callback is assumed. *)
open Con_leche;;
open Source_cached_relational_push;;
open Source_actual_cached_decl_congruence;;
open Source_actual_cached_axiom;;
open Source_actual_cached_basis_quotient;;
open Source_cached_core_congruence;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_indexed_worker_twins;;
open Source_indexed_env;;
let SOURCE_INDEXED_AXIOM_GUARDS_CONGRUENCE = prove
 (`!left right.(!n.source_indexedFind left n=source_indexedFind right n) ==>
   (!cv.source_indexedStdAxiomOk left cv=source_indexedStdAxiomOk right cv) /\
   (!cv.source_indexedTrustCompilerOk left cv=source_indexedTrustCompilerOk right cv) /\
   (!c.source_indexedReduceStoredOk left c=source_indexedReduceStoredOk right c) /\
   (!c.source_indexedReduceElemOk left c=source_indexedReduceElemOk right c) /\
   (!cv.source_indexedOfReduceAxOk left cv=source_indexedOfReduceAxOk right cv)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_STD_AXIOM_OK;SOURCE_INDEXED_TRUST_COMPILER_OK;
    SOURCE_INDEXED_REDUCE_STORED_OK;SOURCE_INDEXED_REDUCE_ELEM_OK;SOURCE_INDEXED_OF_REDUCE_AX_OK]);;
let SOURCE_ACTUAL_CACHED_AXIOM_AFTER_TWINS = prove
 (`!left right cv.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedAxiomAfter left cv)(source_actualCachedAxiomAfter right cv)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`left:source_indexed_env`;`right:source_indexed_env`]
    SOURCE_INDEXED_AXIOM_GUARDS_CONGRUENCE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_TWIN];STRIP_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_AXIOM_AFTER] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[SOURCE_CACHED_REL_THROW;SOURCE_CACHED_REL_PURE;
    SOURCE_INDEXED_PUSHED_REFL;SOURCE_INDEXED_PUSHED_PUSH]);;
let SOURCE_ACTUAL_CACHED_AXIOM_TWINS = prove
 (`!fuel mode exclusive key left right cv.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedCheckAxiom fuel mode exclusive key left cv)
    (source_actualCachedCheckAxiom fuel mode exclusive key right cv)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_cachedReadEq left right` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_READ_EQ;SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_CHECK_AXIOM;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[SOURCE_CACHED_REL_THROW;SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_REFL] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_AXIOM_AFTER_TWINS]);;
let SOURCE_ACTUAL_CACHED_BASIS_ONE_TWINS = prove
 (`!left right ci.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedBasisOne left ci)(source_actualCachedBasisOne right ci)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_indexedFind left(ci_name ci)=source_indexedFind right(ci_name ci)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_TWIN];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_BASIS_ONE] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN
  SIMP_TAC[SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_PUSH]);;
let SOURCE_ACTUAL_CACHED_BASIS_MANY_TWINS = prove
 (`!ds left right.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedBasisMany ds left)(source_actualCachedBasisMany ds right)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[SOURCE_ACTUAL_CACHED_BASIS_MANY;SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_REFL];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BASIS_MANY] THEN
    MATCH_MP_TAC SOURCE_CACHED_REL_BIND_PUSH THEN
    ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BASIS_ONE_TWINS]]);;
let SOURCE_ACTUAL_CACHED_BASIS_TWINS = prove
 (`!left right kind.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedCheckBasis left kind)(source_actualCachedCheckBasis right kind)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_indexedFind left eqName=source_indexedFind right eqName`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_TWIN];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_BASIS] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BASIS_MANY_TWINS]);;
let SOURCE_ACTUAL_CACHED_QUOTIENT_TWINS = prove
 (`!left right kind cv.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedCheckQuotient left kind cv)(source_actualCachedCheckQuotient right kind cv)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_QUOTIENT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[SOURCE_CACHED_REL_THROW;SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_REFL;
    SOURCE_ACTUAL_CACHED_BASIS_TWINS]);;
let source_actual_cached_axiom_twins_theorems=[
 "SOURCE_INDEXED_AXIOM_GUARDS_CONGRUENCE",SOURCE_INDEXED_AXIOM_GUARDS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_AXIOM_AFTER_TWINS",SOURCE_ACTUAL_CACHED_AXIOM_AFTER_TWINS;
 "SOURCE_ACTUAL_CACHED_AXIOM_TWINS",SOURCE_ACTUAL_CACHED_AXIOM_TWINS;
 "SOURCE_ACTUAL_CACHED_BASIS_ONE_TWINS",SOURCE_ACTUAL_CACHED_BASIS_ONE_TWINS;
 "SOURCE_ACTUAL_CACHED_BASIS_MANY_TWINS",SOURCE_ACTUAL_CACHED_BASIS_MANY_TWINS;
 "SOURCE_ACTUAL_CACHED_BASIS_TWINS",SOURCE_ACTUAL_CACHED_BASIS_TWINS;
 "SOURCE_ACTUAL_CACHED_QUOTIENT_TWINS",SOURCE_ACTUAL_CACHED_QUOTIENT_TWINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED AXIOM TWINS VERIFIED] %s\n%!" name)source_actual_cached_axiom_twins_theorems;;
