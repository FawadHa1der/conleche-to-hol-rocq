(* Corrected FEnv-based class readers in the literal block and ordinary
   declaration dispatcher. Only those two reads change. Canonical serial
   agreement follows from actual prefix construction, including failures;
   it is not postulated for arbitrary frozen worker environments. *)
open Con_leche;;
open Source_actual_cached_indexed_classes;;
open Source_actual_cached_block_prefix;;
open Source_actual_cached_former_install;;
open Source_actual_cached_block_pass;;
open Source_actual_cached_block_tail;;
open Source_actual_cached_inductive_dispatch;;
open Source_actual_cached_decl_dispatch;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_indexed_env;;
open Source_inference;;
let SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_PASS = new_definition
 `source_actualCachedIndexedBlockPass fuel mode exclusive key fe p isRec=
   source_cachedBind(source_actualCachedBlockCtorPrefix fuel mode exclusive key fe p isRec)(\ind.
   let fe1=FST ind in let cvs=FST(SND ind) in let p1=FST(SND(SND ind)) in
   let ctors=FST(SND(SND(SND ind))) in let sorts=SND(SND(SND(SND ind))) in
   source_cachedBind(source_cachedLift(source_blockNestCtx p1 cvs(source_indexedFind fe1)))(\q.
   let ctx=FST q in let holes=SND q in
   source_cachedBind(source_actualCachedIndexedCheckBlockClasses fuel mode fe1 p1(source_ctxParams ctx)ctors)(\cls.
   source_cachedBind(source_actualCachedBlockPositivity fuel mode fe1 p1 cvs ctors)(\pos.
   source_cachedBind(source_actualCachedNestSeeds(source_classSeeds ctx holes(SND cls))fuel mode fe1 ctx(SND(SND pos)))(\nest.
    source_cachedPure(fe1,SourceBlockPass(source_indexedEnv fe1)cvs p1 ctors sorts
     (FST pos)(FST(SND pos))(source_ctxParams ctx)(FST cls)(SND cls)(source_stateCtorNfs nest)))))))`;;
let SOURCE_ACTUAL_CACHED_INDEXED_CHECK_BLOCK = new_definition
 `source_actualCachedIndexedCheckBlock fuel mode exclusive key fe block p=
   source_cachedBind(source_cachedLift(source_guard
    (source_nameNodup(MAP(\c.cv_name(FST c))(source_allCtors p)) /\ source_nameNodup(source_memberNames p))
     SourceInvalid SourceDuplicateName))(\unused.
   source_cachedBind source_cachedFlush(\unused.
   source_cachedBind(source_actualCachedIndexedBlockPass fuel mode exclusive key fe p(source_blockRawRec p))(\entry.
    source_actualCachedBlockTail fuel mode exclusive key block(FST entry)(SND entry))))`;;
let SOURCE_ACTUAL_CACHED_INDEXED_CHECK_INDUCTIVE = new_definition
 `source_actualCachedIndexedCheckInductive fuel mode exclusive key fe block np=
   match source_basisPinHit block with
    SOME kind -> source_actualCachedCheckBasis fe kind
    | NONE -> source_cachedBind(source_cachedRequire(source_indParamsOk np block)
      SourceInvalid SourceParameterMismatch)(\unused.
      match source_blockShape np block with
       SOME p -> source_actualCachedIndexedCheckBlock fuel mode exclusive key fe block p
       | NONE -> source_actualCachedShapeless fuel mode exclusive key fe block)`;;
let SOURCE_ACTUAL_CACHED_INDEXED_CHECK_DECL = new_recursive_definition declaration_RECURSION
 `(!fuel mode exclusive key pins fe cv.
    source_actualCachedIndexedCheckDecl fuel mode exclusive key pins fe(DeclAxiom cv)=
     source_actualCachedCheckAxiom fuel mode exclusive key fe cv) /\
  (!fuel mode exclusive key pins fe cv value hint.
    source_actualCachedIndexedCheckDecl fuel mode exclusive key pins fe(DeclDefn cv value hint)=
     source_actualCachedCheckNativeDefn fuel mode exclusive key pins fe cv value hint) /\
  (!fuel mode exclusive key pins fe cv value.
    source_actualCachedIndexedCheckDecl fuel mode exclusive key pins fe(DeclThm cv value)=
     source_cachedThrow(MK_source_error SourceInternal SourceCoreReductionUnsupported)) /\
  (!fuel mode exclusive key pins fe cv value.
    source_actualCachedIndexedCheckDecl fuel mode exclusive key pins fe(DeclOpaque cv value)=
     source_actualCachedCheckNativeOpaque fuel mode exclusive key fe cv value) /\
  (!fuel mode exclusive key pins fe kind.
    source_actualCachedIndexedCheckDecl fuel mode exclusive key pins fe(DeclBasis kind)=
     source_actualCachedCheckBasis fe kind) /\
  (!fuel mode exclusive key pins fe block np.
    source_actualCachedIndexedCheckDecl fuel mode exclusive key pins fe(DeclInd block np)=
     source_actualCachedIndexedCheckInductive fuel mode exclusive key fe block np) /\
  (!fuel mode exclusive key pins fe kind cv.
    source_actualCachedIndexedCheckDecl fuel mode exclusive key pins fe(DeclQuot kind cv)=
     source_actualCachedCheckQuotient fe kind cv)`;;
let SOURCE_ACTUAL_CACHED_INDEXED_CHECK_DECL_STEP = new_definition
 `source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins fe decl=
   source_cachedBind source_cachedFlush
    (\unused.source_actualCachedIndexedCheckDecl fuel mode exclusive key pins fe decl)`;;
let SOURCE_CACHED_BIND_CONTINUATION_CONGRUENCE = prove
 (`!first:source_cached_state->source_error+(A#source_cached_state).
   !left:A->source_cached_state->source_error+(B#source_cached_state). !right.
   (!st a next.first st=INR(a,next) ==> left a=right a) ==>
   source_cachedBind first left=source_cachedBind first right`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM;SOURCE_CACHED_BIND] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC
    `first(x:source_cached_state):source_error+(A#source_cached_state)`(cases "sum")) THEN
  ASM_REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR] THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_ACTUAL_CACHED_INDS_CANONICAL_INDEX = prove
 (`!fuel mode exclusive key before p isRec st answer next.
   source_actualCachedBlockInds fuel mode exclusive key(source_indexedMake before)p isRec st=
    INR(answer,next) ==>
   FST answer=source_indexedMake(source_indexedEnv(FST answer))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_INDS] THEN
  STRUCT_CASES_TAC(ISPEC `source_bs_members p`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CACHED_THROW_NO_RUN;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;
    LET_DEF;LET_END_DEF] THEN
  MESON_TAC[SOURCE_INDEXED_CONS_BLOCK_INDS_CANONICAL;SOURCE_INDEXED_MAKE_ENV;FST]);;
let SOURCE_ACTUAL_CACHED_PREFIX_CANONICAL_INDEX = prove
 (`!fuel mode exclusive key before p isRec st answer next.
   source_actualCachedBlockCtorPrefix fuel mode exclusive key(source_indexedMake before)p isRec st=
    INR(answer,next) ==>
   FST answer=source_indexedMake(source_indexedEnv(FST answer))`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_INDS_CANONICAL_INDEX;FST]);;
let SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CANONICAL_SELF = prove
 (`!fe.fe=source_indexedMake(source_indexedEnv fe) ==>
   !fuel mode p params ctors.
    source_actualCachedIndexedCheckBlockClasses fuel mode fe p params ctors=
     source_actualCachedCheckBlockClasses fuel mode fe p params ctors`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_INDEXED_PASS_CANONICAL = prove
 (`!fuel mode exclusive key before p isRec.
   source_actualCachedIndexedBlockPass fuel mode exclusive key(source_indexedMake before)p isRec=
    source_actualCachedBlockPass fuel mode exclusive key(source_indexedMake before)p isRec`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_PASS;SOURCE_ACTUAL_CACHED_BLOCK_PASS] THEN
  MATCH_MP_TAC SOURCE_CACHED_BIND_CONTINUATION_CONGRUENCE THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    let canonical=MATCH_MP SOURCE_ACTUAL_CACHED_PREFIX_CANONICAL_INDEX th in
    let exact=MATCH_MP SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CANONICAL_SELF canonical in
    REWRITE_TAC[LET_DEF;LET_END_DEF;exact]));;
let SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_CANONICAL = prove
 (`!fuel mode exclusive key before block p.
   source_actualCachedIndexedCheckBlock fuel mode exclusive key(source_indexedMake before)block p=
    source_actualCachedCheckBlock fuel mode exclusive key(source_indexedMake before)block p`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_BLOCK;SOURCE_ACTUAL_CACHED_CHECK_BLOCK;
    SOURCE_ACTUAL_CACHED_INDEXED_PASS_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_INDEXED_INDUCTIVE_CANONICAL = prove
 (`!fuel mode exclusive key before block np.
   source_actualCachedIndexedCheckInductive fuel mode exclusive key(source_indexedMake before)block np=
    source_actualCachedCheckInductive fuel mode exclusive key(source_indexedMake before)block np`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_INDUCTIVE;SOURCE_ACTUAL_CACHED_CHECK_INDUCTIVE;
    SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_INDEXED_DECL_CANONICAL = prove
 (`!decl fuel mode exclusive key pins before.
   source_actualCachedIndexedCheckDecl fuel mode exclusive key pins(source_indexedMake before)decl=
    source_actualCachedCheckDecl fuel mode exclusive key pins(source_indexedMake before)decl`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_DECL;SOURCE_ACTUAL_CACHED_CHECK_DECL;
    SOURCE_ACTUAL_CACHED_INDEXED_INDUCTIVE_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_INDEXED_STEP_CANONICAL = prove
 (`!fuel mode exclusive key pins before decl.
   source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins(source_indexedMake before)decl=
    source_actualCachedCheckDeclStep fuel mode exclusive key pins(source_indexedMake before)decl`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_DECL_STEP;SOURCE_ACTUAL_CACHED_CHECK_DECL_STEP;
    SOURCE_ACTUAL_CACHED_INDEXED_DECL_CANONICAL]);;
let source_actual_cached_indexed_blocks_theorems=[
 "SOURCE_CACHED_BIND_CONTINUATION_CONGRUENCE",SOURCE_CACHED_BIND_CONTINUATION_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_INDS_CANONICAL_INDEX",SOURCE_ACTUAL_CACHED_INDS_CANONICAL_INDEX;
 "SOURCE_ACTUAL_CACHED_PREFIX_CANONICAL_INDEX",SOURCE_ACTUAL_CACHED_PREFIX_CANONICAL_INDEX;
 "SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CANONICAL_SELF",SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CANONICAL_SELF;
 "SOURCE_ACTUAL_CACHED_INDEXED_PASS_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_PASS_CANONICAL;
 "SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_BLOCK_CANONICAL;
 "SOURCE_ACTUAL_CACHED_INDEXED_INDUCTIVE_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_INDUCTIVE_CANONICAL;
 "SOURCE_ACTUAL_CACHED_INDEXED_DECL_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_DECL_CANONICAL;
 "SOURCE_ACTUAL_CACHED_INDEXED_STEP_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_STEP_CANONICAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED INDEXED BLOCKS VERIFIED] %s\n%!" name)source_actual_cached_indexed_blocks_theorems;;

