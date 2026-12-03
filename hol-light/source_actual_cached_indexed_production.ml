(* The corrected indexed dispatcher reaches the literal installation
   fold and full byte pipeline. Canonicality is derived after every
   successful install, so the existing serial fueled-run consumer applies
   without assuming an entire-prefix simulation or a common fuel bound. *)
open Con_leche;;
open Source_actual_cached_indexed_blocks;;
open Source_actual_cached_install_step;;
open Source_actual_cached_install_run;;
open Source_actual_cached_fresh_dispatch;;
open Source_actual_cached_production;;
open Source_actual_cached_bytes;;
open Source_cached_calls;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_split_install;;
open Source_table_records;;
open Source_fueled_run;;
open Source_fueled_scopes;;
open Source_byte_pipeline;;
open Source_split_bytes;;
open Source_preparation;;
open Full_false;;
let SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP = new_definition
 `source_actualCachedIndexedInstallStep fuel mode exclusive key pins i fe pending decl st=
   match source_cachedTrySeparable exclusive key i fe pending decl st with
    SOME result -> result
    | NONE -> source_cachedBind
      (source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins fe decl)
      (\out.source_cachedPure(out,pending))st`;;
let SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL = new_definition
 `source_actualCachedIndexedInstallDecl fuel mode exclusive key pins p decl=
   let i=FST p in let fe=FST(SND p) in let pending=SND(SND p) in
   if source_andPinOk decl then
    match source_actualCachedIndexedInstallStep fuel mode exclusive key pins i fe pending decl source_cachedEmpty with
     INL err -> INL(err,i)
     | INR q -> INR(SUC i,FST q)
   else INL(MK_source_error SourceInvalid SourceReservedName,i)`;;
let SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_FOLD = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key pins p.source_actualCachedIndexedInstallFold [] fuel mode exclusive key pins p=INR p) /\
  (!decl ds fuel mode exclusive key pins p.
    source_actualCachedIndexedInstallFold(CONS decl ds)fuel mode exclusive key pins p=
     source_splitTaggedBind(source_actualCachedIndexedInstallDecl fuel mode exclusive key pins p decl)
      (source_actualCachedIndexedInstallFold ds fuel mode exclusive key pins))`;;
let SOURCE_ACTUAL_CACHED_INDEXED_CHECK_DECLS = new_definition
 `source_actualCachedIndexedCheckDecls fuel mode exclusive key pins ds=
   source_splitTaggedBind
    (source_actualCachedIndexedInstallFold ds fuel mode exclusive key pins(0,source_indexedMake source_fullEmpty,[]))
    (\p.source_splitTaggedBind
      (source_actualCachedPendingList(SND(SND p))fuel mode exclusive key(FST(SND p)))
      (\unused.INR(source_indexedEnv(FST(SND p)))))`;;
let SOURCE_ACTUAL_CACHED_INDEXED_RUN_STREAM = new_definition
 `source_actualCachedIndexedRunStream pre fuel mode exclusive key pins chunks=
   match full_parseChunks chunks with
    INL err -> INL(SourceSplitInputFailure err)
    | INR st -> match source_actualCachedIndexedCheckDecls fuel mode exclusive key pins
       (source_prepare pre(st_decls st)) with
      INL err -> INL(SourceSplitCheckFailure(FST err)(SND err))
      | INR out -> INR out`;;
let SOURCE_ACTUAL_CACHED_INDEXED_RUN_BYTES = new_definition
 `source_actualCachedIndexedRunBytes fuel mode exclusive key pins chunks=
   match source_builtinPreludeE with
    INL err -> INL(SourceSplitPreludeFailure err)
    | INR pre -> source_actualCachedIndexedRunStream pre fuel mode exclusive key pins chunks`;;
let SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP_CANONICAL = prove
 (`!fuel mode exclusive key pins i before pending decl st.
   source_actualCachedIndexedInstallStep fuel mode exclusive key pins i(source_indexedMake before)pending decl st=
    source_actualCachedInstallStep fuel mode exclusive key pins i(source_indexedMake before)pending decl st`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP;SOURCE_ACTUAL_CACHED_INSTALL_STEP;
    SOURCE_ACTUAL_CACHED_INDEXED_STEP_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL_CANONICAL = prove
 (`!fuel mode exclusive key pins i before pending decl.
   source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,source_indexedMake before,pending)decl=
    source_actualCachedInstallDecl fuel mode exclusive key pins(i,source_indexedMake before,pending)decl`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL;SOURCE_ACTUAL_CACHED_INSTALL_DECL;
    LET_DEF;LET_END_DEF;FST;SND;SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_INSTALL_CANONICAL_OUTPUT = prove
 (`!fuel mode exclusive key pins i before pending decl j out pending'.
   source_actualCachedInstallDecl fuel mode exclusive key pins(i,source_indexedMake before,pending)decl=
    INR(j,out,pending') ==> out=source_indexedMake(source_indexedEnv out)`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_DECL_FRESH;SOURCE_INDEXED_CHAIN_REFL;
    SOURCE_INDEXED_CHAIN_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_INDEXED_FOLD_CANONICAL = prove
 (`!ds fuel mode exclusive key pins before i pending.
   source_actualCachedIndexedInstallFold ds fuel mode exclusive key pins(i,source_indexedMake before,pending)=
    source_actualCachedInstallFold ds fuel mode exclusive key pins(i,source_indexedMake before,pending)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_FOLD;SOURCE_ACTUAL_CACHED_INSTALL_FOLD];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_FOLD;
    SOURCE_ACTUAL_CACHED_INSTALL_FOLD;SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL_CANONICAL] THEN
  STRUCT_CASES_TAC(ISPEC
    `source_actualCachedInstallDecl fuel mode exclusive key pins(i,source_indexedMake before,pending)h`
    (cases "sum")) THEN ASM_REWRITE_TAC[SOURCE_SPLIT_TAGGED_INL;SOURCE_SPLIT_TAGGED_INR] THEN
  MP_TAC(ISPEC `a:num#source_indexed_env#source_split_pending list`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `rest:source_indexed_env#source_split_pending list`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `rest:source_indexed_env#source_split_pending list`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `out:source_indexed_env`(X_CHOOSE_THEN `pending':source_split_pending list`
    SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `out=source_indexedMake(source_indexedEnv out)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_CANONICAL_OUTPUT];
    ASM_MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_INDEXED_PRODUCTION_EXACT = prove
 (`!fuel mode exclusive key pins ds.
   source_actualCachedIndexedCheckDecls fuel mode exclusive key pins ds=
    source_actualCachedCheckDecls fuel mode exclusive key pins ds`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_DECLS;SOURCE_ACTUAL_CACHED_CHECK_DECLS;
    SOURCE_ACTUAL_CACHED_INDEXED_FOLD_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_INDEXED_PRODUCTION_FUELED = prove
 (`!fuel mode exclusive key pins ds out.
   source_actualCachedIndexedCheckDecls fuel mode exclusive key pins ds=INR out ==>
   source_fueledRun mode pins ds source_fullEmpty out`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_PRODUCTION_EXACT] THEN
  MATCH_ACCEPT_TAC SOURCE_ACTUAL_CACHED_CHECK_DECLS_FUELED);;
let SOURCE_ACTUAL_CACHED_INDEXED_BYTES_EXACT = prove
 (`(!pre fuel mode exclusive key pins chunks.
    source_actualCachedIndexedRunStream pre fuel mode exclusive key pins chunks=
     source_actualCachedRunStream pre fuel mode exclusive key pins chunks) /\
   (!fuel mode exclusive key pins chunks.
    source_actualCachedIndexedRunBytes fuel mode exclusive key pins chunks=
     source_actualCachedRunBytes fuel mode exclusive key pins chunks)`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_RUN_BYTES;SOURCE_ACTUAL_CACHED_RUN_BYTES;
    SOURCE_ACTUAL_CACHED_INDEXED_RUN_STREAM;SOURCE_ACTUAL_CACHED_RUN_STREAM;
    SOURCE_ACTUAL_CACHED_INDEXED_PRODUCTION_EXACT]);;
let SOURCE_ACTUAL_CACHED_INDEXED_BYTES_FUELED = prove
 (`!fuel mode exclusive key pins chunks out.
   source_actualCachedIndexedRunBytes fuel mode exclusive key pins chunks=INR out ==>
   source_fueledPrefixShape out /\
   ?pre st.source_builtinPreludeE=INR pre /\ full_parseChunks chunks=INR st /\
    source_fueledRun mode pins(source_prepare pre(st_decls st))source_fullEmpty out`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_BYTES_EXACT] THEN
  MATCH_ACCEPT_TAC SOURCE_ACTUAL_CACHED_BYTES_FUELED);;
let SOURCE_ACTUAL_CACHED_INDEXED_BYTES_FALSE_RECORD = prove
 (`!fuel mode exclusive key pins chunks out.
   full_chunksHaveFalseRecords chunks /\
   source_actualCachedIndexedRunBytes fuel mode exclusive key pins chunks=INR out ==>
   ?pre st n v.source_builtinPreludeE=INR pre /\ full_parseChunks chunks=INR st /\
    MEM(DeclThm(MK_constant_val n[](EConst falseName[]))v)(source_prepare pre(st_decls st)) /\
    source_fueledRun mode pins(source_prepare pre(st_decls st))source_fullEmpty out`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_BYTES_EXACT] THEN
  MATCH_ACCEPT_TAC SOURCE_ACTUAL_CACHED_BYTES_FALSE_RECORD);;
let source_actual_cached_indexed_production_theorems=[
 "SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_STEP_CANONICAL;
 "SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL_CANONICAL;
 "SOURCE_ACTUAL_CACHED_INSTALL_CANONICAL_OUTPUT",SOURCE_ACTUAL_CACHED_INSTALL_CANONICAL_OUTPUT;
 "SOURCE_ACTUAL_CACHED_INDEXED_FOLD_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_FOLD_CANONICAL;
 "SOURCE_ACTUAL_CACHED_INDEXED_PRODUCTION_EXACT",SOURCE_ACTUAL_CACHED_INDEXED_PRODUCTION_EXACT;
 "SOURCE_ACTUAL_CACHED_INDEXED_PRODUCTION_FUELED",SOURCE_ACTUAL_CACHED_INDEXED_PRODUCTION_FUELED;
 "SOURCE_ACTUAL_CACHED_INDEXED_BYTES_EXACT",SOURCE_ACTUAL_CACHED_INDEXED_BYTES_EXACT;
 "SOURCE_ACTUAL_CACHED_INDEXED_BYTES_FUELED",SOURCE_ACTUAL_CACHED_INDEXED_BYTES_FUELED;
 "SOURCE_ACTUAL_CACHED_INDEXED_BYTES_FALSE_RECORD",SOURCE_ACTUAL_CACHED_INDEXED_BYTES_FALSE_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED INDEXED PRODUCTION VERIFIED] %s\n%!" name)source_actual_cached_indexed_production_theorems;;

