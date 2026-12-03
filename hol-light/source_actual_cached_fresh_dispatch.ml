(* Fresh-chain closure for every literal installation arm. This proof is
   independent of cache soundness and of the completed-prefix invariant
   that the final pending-check induction will establish later. *)
open Con_leche;;
open Source_actual_cached_fresh_formers;;
open Source_actual_cached_fresh_block;;
open Source_actual_cached_axiom;;
open Source_actual_cached_decl_common;;
open Source_actual_cached_native_definition;;
open Source_actual_cached_reduce_pin;;
open Source_actual_cached_basis_quotient;;
open Source_actual_cached_inductive_dispatch;;
open Source_actual_cached_decl_dispatch;;
open Source_actual_cached_install_step;;
open Source_cached_separable_install;;
open Source_cached_install_guards;;
open Source_cached_calls;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_BASIS_MANY_FRESH = prove
 (`!ds before fe st out next.
   source_indexedPushChain before fe /\ source_actualCachedBasisMany ds fe st=INR(out,next) ==>
   source_indexedPushChain before out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BASIS_MANY;SOURCE_CACHED_PURE_RUN] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BASIS_MANY;SOURCE_CACHED_BIND_RUN;
    SOURCE_ACTUAL_CACHED_BASIS_ONE_RUN] THEN ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_PUSH]);;
let SOURCE_ACTUAL_CACHED_BASIS_FRESH = prove
 (`!before fe kind st out next.
   source_indexedPushChain before fe /\ source_actualCachedCheckBasis fe kind st=INR(out,next) ==>
   source_indexedPushChain before out`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_BASIS;SOURCE_CACHED_BIND_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_BASIS_MANY_FRESH]);;
let SOURCE_ACTUAL_CACHED_AXIOM_FRESH = prove
 (`!fuel mode exclusive key before fe cv st out next.
   source_indexedPushChain before fe /\
   source_actualCachedCheckAxiom fuel mode exclusive key fe cv st=INR(out,next) ==>
   source_indexedPushChain before out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_AXIOM;SOURCE_ACTUAL_CACHED_AXIOM_AFTER] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_CACHED_THROW_NO_RUN;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_FRESH;SOURCE_INDEXED_CHAIN_PUSH;ci_name;toConstantVal]);;
let SOURCE_ACTUAL_CACHED_NATIVE_DEFN_FRESH = prove
 (`!fuel mode exclusive key pins before fe cv value hint st out next.
   source_indexedPushChain before fe /\
   source_actualCachedCheckNativeDefn fuel mode exclusive key pins fe cv value hint st=INR(out,next) ==>
   source_indexedPushChain before out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_NATIVE_DEFN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_THROW_NO_RUN;
    SOURCE_ACTUAL_CACHED_CHECK_DEFN_CI;SOURCE_CACHED_PURE_RUN] THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_FRESH;SOURCE_INDEXED_CHAIN_PUSH;ci_name;toConstantVal]);;
let SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_FRESH = prove
 (`!fuel mode exclusive key before fe cv value st out next.
   source_indexedPushChain before fe /\
   source_actualCachedCheckNativeOpaque fuel mode exclusive key fe cv value st=INR(out,next) ==>
   source_indexedPushChain before out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_NATIVE_OPAQUE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_THROW_NO_RUN;
    SOURCE_ACTUAL_CACHED_CHECK_OPAQUE_CI;SOURCE_CACHED_PURE_RUN] THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_FRESH;SOURCE_INDEXED_CHAIN_PUSH;ci_name;toConstantVal]);;
let SOURCE_ACTUAL_CACHED_DECL_FRESH = prove
 (`!decl fuel mode exclusive key pins before fe st out next.
   source_indexedPushChain before fe /\
   source_actualCachedCheckDecl fuel mode exclusive key pins fe decl st=INR(out,next) ==>
   source_indexedPushChain before out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_DECL;SOURCE_CACHED_THROW_NO_RUN;
    SOURCE_ACTUAL_CACHED_INDUCTIVE_RUN;SOURCE_ACTUAL_CACHED_CHECK_QUOTIENT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_CACHED_THROW_NO_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_AXIOM_FRESH;SOURCE_ACTUAL_CACHED_NATIVE_DEFN_FRESH;
    SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_FRESH;SOURCE_ACTUAL_CACHED_BASIS_FRESH;
    SOURCE_ACTUAL_CACHED_CHECK_BLOCK_FRESH]);;
let SOURCE_CACHED_SEPARABLE_FRESH = prove
 (`!decl exclusive key i before fe pending st out pending' next.
   source_indexedPushChain before fe /\
   source_cachedTrySeparable exclusive key i fe pending decl st=SOME(INR((out,pending'),next)) ==>
   source_indexedPushChain before out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_TRY_SEPARABLE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"]) THEN
  REWRITE_TAC[injectivity "option";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ;
    SOURCE_CACHED_INSTALL_GUARDS] THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_CACHED_HEADER_FRESH;SOURCE_INDEXED_CHAIN_PUSH;ci_name;toConstantVal;PAIR]);;
let SOURCE_ACTUAL_CACHED_INSTALL_STEP_FRESH = prove
 (`!fuel mode exclusive key pins i before fe pending decl st out pending' next.
   source_indexedPushChain before fe /\
   source_actualCachedInstallStep fuel mode exclusive key pins i fe pending decl st=INR((out,pending'),next) ==>
   source_indexedPushChain before out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_STEP] THEN
  STRUCT_CASES_TAC(ISPEC `source_cachedTrySeparable exclusive key i fe pending decl st`(cases "option")) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_DECL_STEP;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  ASM_MESON_TAC[SOURCE_CACHED_SEPARABLE_FRESH;SOURCE_ACTUAL_CACHED_DECL_FRESH]);;
let SOURCE_ACTUAL_CACHED_INSTALL_DECL_FRESH = prove
 (`!fuel mode exclusive key pins i before fe pending decl j out pending'.
   source_indexedPushChain before fe /\
   source_actualCachedInstallDecl fuel mode exclusive key pins(i,fe,pending)decl=INR(j,out,pending') ==>
   source_indexedPushChain before out`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_DECL_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_STEP_FRESH]);;
let source_actual_cached_fresh_dispatch_theorems=[
 "SOURCE_ACTUAL_CACHED_BASIS_MANY_FRESH",SOURCE_ACTUAL_CACHED_BASIS_MANY_FRESH;
 "SOURCE_ACTUAL_CACHED_BASIS_FRESH",SOURCE_ACTUAL_CACHED_BASIS_FRESH;
 "SOURCE_ACTUAL_CACHED_AXIOM_FRESH",SOURCE_ACTUAL_CACHED_AXIOM_FRESH;
 "SOURCE_ACTUAL_CACHED_NATIVE_DEFN_FRESH",SOURCE_ACTUAL_CACHED_NATIVE_DEFN_FRESH;
 "SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_FRESH",SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_FRESH;
 "SOURCE_ACTUAL_CACHED_DECL_FRESH",SOURCE_ACTUAL_CACHED_DECL_FRESH;
 "SOURCE_CACHED_SEPARABLE_FRESH",SOURCE_CACHED_SEPARABLE_FRESH;
 "SOURCE_ACTUAL_CACHED_INSTALL_STEP_FRESH",SOURCE_ACTUAL_CACHED_INSTALL_STEP_FRESH;
 "SOURCE_ACTUAL_CACHED_INSTALL_DECL_FRESH",SOURCE_ACTUAL_CACHED_INSTALL_DECL_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED FRESH DISPATCH VERIFIED] %s\n%!" name)source_actual_cached_fresh_dispatch_theorems;;
