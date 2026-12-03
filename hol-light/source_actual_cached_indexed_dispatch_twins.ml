(* Full corrected ParsedC dispatch and actual installation step at
   worker/serial twin indices. The relation preserves the ordered delta,
   pending records, cache, and identical failures. It does not identify
   the worker's deliberately empty local environment with the serial one. *)
open Con_leche;;
open Source_actual_cached_indexed_blocks;;
open Source_actual_cached_indexed_production;;
open Source_actual_cached_pass_twins;;
open Source_actual_cached_tail_twins;;
open Source_actual_cached_axiom_twins;;
open Source_actual_cached_native_twins;;
open Source_actual_cached_decl_congruence;;
open Source_actual_cached_inductive_dispatch;;
open Source_actual_cached_prefix_congruence;;
open Source_cached_relational_push;;
open Source_cached_separable_twins;;
open Source_cached_core_congruence;;
open Source_cached_calls;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_block_pass_records;;
open Source_inference;;
let SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_TWINS = prove
 (`!fuel mode exclusive key left right block p.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedIndexedCheckBlock fuel mode exclusive key left block p)
    (source_actualCachedIndexedCheckBlock fuel mode exclusive key right block p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_BLOCK] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND THEN
  EXISTS_TAC `source_cachedPassRel left right` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_INDEXED_PASS_TWINS];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`a:source_indexed_env#source_block_pass`;`b:source_indexed_env#source_block_pass`] THEN
  REWRITE_TAC[SOURCE_CACHED_PASS_REL] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_MONO THEN
  EXISTS_TAC `source_indexedPushedFrom(FST(a:source_indexed_env#source_block_pass))(FST(b:source_indexed_env#source_block_pass))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ACTUAL_CACHED_BLOCK_TAIL_TWINS THEN
    ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_TWINS];
    ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_TRANS]]);;
let SOURCE_ACTUAL_CACHED_SHAPELESS_TWINS = prove
 (`!fuel mode exclusive key left right block.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedShapeless fuel mode exclusive key left block)
    (source_actualCachedShapeless fuel mode exclusive key right block)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_cachedReadEq left right` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE;SOURCE_CACHED_READ_EQ];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_SHAPELESS;SOURCE_ACTUAL_CACHED_SHAPELESS_FORMERS_CONGRUENCE] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN SIMP_TAC[SOURCE_CACHED_REL_THROW]);;
let SOURCE_ACTUAL_CACHED_INDEXED_INDUCTIVE_TWINS = prove
 (`!fuel mode exclusive key left right block np.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedIndexedCheckInductive fuel mode exclusive key left block np)
    (source_actualCachedIndexedCheckInductive fuel mode exclusive key right block np)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_INDUCTIVE] THEN
  STRUCT_CASES_TAC(ISPEC `source_basisPinHit(block:constant_info list):basis_kind option`(cases "option")) THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `source_blockShape np(block:constant_info list):source_block_shape option`(cases "option")) THEN
    ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_TWINS;SOURCE_ACTUAL_CACHED_SHAPELESS_TWINS];
    ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BASIS_TWINS]]);;
let SOURCE_ACTUAL_CACHED_INDEXED_DECL_TWINS = prove
 (`!decl fuel mode exclusive key pins left right.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedIndexedCheckDecl fuel mode exclusive key pins left decl)
    (source_actualCachedIndexedCheckDecl fuel mode exclusive key pins right decl)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_DECL;SOURCE_ACTUAL_CACHED_AXIOM_TWINS;
    SOURCE_ACTUAL_CACHED_NATIVE_DEFN_TWINS;SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_TWINS;
    SOURCE_ACTUAL_CACHED_BASIS_TWINS;SOURCE_ACTUAL_CACHED_INDEXED_INDUCTIVE_TWINS;
    SOURCE_ACTUAL_CACHED_QUOTIENT_TWINS;SOURCE_CACHED_REL_THROW]);;
let SOURCE_ACTUAL_CACHED_INDEXED_STEP_TWINS = prove
 (`!decl fuel mode exclusive key pins left right.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins left decl)
    (source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins right decl)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_DECL_STEP] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_INDEXED_DECL_TWINS]);;
let SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP_TWINS = prove
 (`!decl fuel mode exclusive key pins i left right pending.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedPayload left right)
    (source_actualCachedIndexedInstallStep fuel mode exclusive key pins i left pending decl)
    (source_actualCachedIndexedInstallStep fuel mode exclusive key pins i right pending decl)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CACHED_REL_RUN] THEN X_GEN_TAC `st:source_cached_state` THEN
  MP_TAC(SPECL[`decl:declaration`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;`i:num`;
    `left:source_indexed_env`;`right:source_indexed_env`;`pending:source_split_pending list`;
    `st:source_cached_state`]SOURCE_CACHED_SEPARABLE_TWINS) THEN ASM_REWRITE_TAC[SOURCE_CACHED_TWIN_INSTALL] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
   (DISJ_CASES_THEN2 (X_CHOOSE_THEN `err:source_error` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `cs:constant_info list`(X_CHOOSE_THEN `Q:source_proj_table list`
     (X_CHOOSE_THEN `pending':source_split_pending list`(X_CHOOSE_THEN `next:source_cached_state` STRIP_ASSUME_TAC)))))) THENL
   [SUBGOAL_THEN `source_cachedRelRun(source_indexedPushedPayload left right)
     (source_cachedBind(source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins left decl)
       (\out.source_cachedPure(out,pending)))
     (source_cachedBind(source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins right decl)
       (\out.source_cachedPure(out,pending)))` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_CACHED_REL_BIND THEN EXISTS_TAC `source_indexedPushedFrom left right` THEN
      ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_INDEXED_STEP_TWINS;SOURCE_CACHED_REL_PURE;
        SOURCE_INDEXED_PUSHED_PAYLOAD;FST;SND];
      REWRITE_TAC[SOURCE_CACHED_REL_RUN] THEN DISCH_THEN(MP_TAC o SPEC `st:source_cached_state`) THEN
      ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP]];
    ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP] THEN MESON_TAC[];
    ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP] THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`source_indexedDelta left cs Q,pending':source_indexed_env#source_split_pending list`;
      `source_indexedDelta right cs Q,pending':source_indexed_env#source_split_pending list`;
      `next:source_cached_state`] THEN
    REWRITE_TAC[SOURCE_INDEXED_PUSHED_PAYLOAD;FST;SND;SOURCE_INDEXED_PUSHED_FROM] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_INDEXED_WORKER_TRANSFER = prove
 (`!B slots fe decl fuel mode exclusive key pins i pending st workerOut pending' next.
   source_indexedBelow fe /\ source_indexedViewAgrees B slots fe /\
   source_actualCachedIndexedInstallStep fuel mode exclusive key pins i
    (source_indexedWorkerView B slots(source_indexedVisible fe))pending decl st=
     INR((workerOut,pending'),next) ==>
   ?cs Q.source_actualCachedIndexedInstallStep fuel mode exclusive key pins i fe pending decl st=
     INR((source_indexedDelta fe cs Q,pending'),next) /\
    workerOut=source_indexedDelta(source_indexedWorkerView B slots(source_indexedVisible fe))cs Q /\
    source_indexedTwin workerOut(source_indexedDelta fe cs Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedTwin(source_indexedWorkerView B slots(source_indexedVisible fe))fe`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_WORKER_TWIN];ALL_TAC] THEN
  MP_TAC(SPECL[`decl:declaration`;`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;
    `key:kexpr->num->num`;`pins:nat_pin_set list`;`i:num`;
    `source_indexedWorkerView B slots(source_indexedVisible fe)`;
    `fe:source_indexed_env`;`pending:source_split_pending list`]
    SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP_TWINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_CACHED_REL_RESULT) THEN
  REWRITE_TAC[SOURCE_INDEXED_PUSHED_PAYLOAD;SOURCE_INDEXED_PUSHED_FROM;FORALL_PAIR_THM;FST;SND] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_TWINS;SOURCE_INDEXED_PUSHED_FROM;FST;SND]);;
let source_actual_cached_indexed_dispatch_twins_theorems=[
 "SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_TWINS",SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_TWINS;
 "SOURCE_ACTUAL_CACHED_SHAPELESS_TWINS",SOURCE_ACTUAL_CACHED_SHAPELESS_TWINS;
 "SOURCE_ACTUAL_CACHED_INDEXED_INDUCTIVE_TWINS",SOURCE_ACTUAL_CACHED_INDEXED_INDUCTIVE_TWINS;
 "SOURCE_ACTUAL_CACHED_INDEXED_DECL_TWINS",SOURCE_ACTUAL_CACHED_INDEXED_DECL_TWINS;
 "SOURCE_ACTUAL_CACHED_INDEXED_STEP_TWINS",SOURCE_ACTUAL_CACHED_INDEXED_STEP_TWINS;
 "SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP_TWINS",SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP_TWINS;
 "SOURCE_ACTUAL_CACHED_INDEXED_WORKER_TRANSFER",SOURCE_ACTUAL_CACHED_INDEXED_WORKER_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED INDEXED DISPATCH TWINS VERIFIED] %s\n%!" name)source_actual_cached_indexed_dispatch_twins_theorems;;
