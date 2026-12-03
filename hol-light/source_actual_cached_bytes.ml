(* A separately named connected source pipeline: unchanged full byte
   parser, pinned prelude, exact preparation, and the actual two-phase
   cached checker. The legacy checked pipeline remains untouched. *)
open Con_leche;;
open Source_actual_cached_production;;
open Source_byte_pipeline;;
open Source_split_bytes;;
open Source_preparation;;
open Source_fueled_scopes;;
open Full_false;;
let SOURCE_ACTUAL_CACHED_RUN_STREAM = new_definition
 `source_actualCachedRunStream pre fuel mode exclusive key pins chunks=
   match full_parseChunks chunks with
    INL err -> INL(SourceSplitInputFailure err)
    | INR st -> match source_actualCachedCheckDecls fuel mode exclusive key pins
       (source_prepare pre(st_decls st)) with
      INL err -> INL(SourceSplitCheckFailure(FST err)(SND err))
      | INR out -> INR out`;;
let SOURCE_ACTUAL_CACHED_RUN_BYTES = new_definition
 `source_actualCachedRunBytes fuel mode exclusive key pins chunks=
   match source_builtinPreludeE with
    INL err -> INL(SourceSplitPreludeFailure err)
    | INR pre -> source_actualCachedRunStream pre fuel mode exclusive key pins chunks`;;
let SOURCE_ACTUAL_CACHED_STREAM_SUCCESS = prove
 (`!pre fuel mode exclusive key pins chunks out.
   source_actualCachedRunStream pre fuel mode exclusive key pins chunks=INR out <=>
   ?st.full_parseChunks chunks=INR st /\
    source_actualCachedCheckDecls fuel mode exclusive key pins(source_prepare pre(st_decls st))=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_RUN_STREAM] THEN
  STRUCT_CASES_TAC(ISPEC `full_parseChunks chunks`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";UNWIND_THM1;UNWIND_THM2] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedCheckDecls fuel mode exclusive key pins(source_prepare pre(st_decls a))`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum"]);;
let SOURCE_ACTUAL_CACHED_BYTES_SUCCESS = prove
 (`!fuel mode exclusive key pins chunks out.
   source_actualCachedRunBytes fuel mode exclusive key pins chunks=INR out <=>
   ?pre st.source_builtinPreludeE=INR pre /\ full_parseChunks chunks=INR st /\
    source_actualCachedCheckDecls fuel mode exclusive key pins(source_prepare pre(st_decls st))=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_RUN_BYTES] THEN
  STRUCT_CASES_TAC(ISPEC `source_builtinPreludeE`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";SOURCE_ACTUAL_CACHED_STREAM_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_BYTES_FUELED = prove
 (`!fuel mode exclusive key pins chunks out.
   source_actualCachedRunBytes fuel mode exclusive key pins chunks=INR out ==>
   source_fueledPrefixShape out /\
   ?pre st.source_builtinPreludeE=INR pre /\ full_parseChunks chunks=INR st /\
    source_fueledRun mode pins(source_prepare pre(st_decls st))source_fullEmpty out`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_BYTES_SUCCESS] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_CHECK_DECLS_FUELED;SOURCE_FUELED_ACCEPTED_SHAPE]);;
let SOURCE_ACTUAL_CACHED_BYTES_FALSE_RECORD = prove
 (`!fuel mode exclusive key pins chunks out.
   full_chunksHaveFalseRecords chunks /\
   source_actualCachedRunBytes fuel mode exclusive key pins chunks=INR out ==>
   ?pre st n v.source_builtinPreludeE=INR pre /\ full_parseChunks chunks=INR st /\
    MEM(DeclThm(MK_constant_val n[](EConst falseName[]))v)(source_prepare pre(st_decls st)) /\
    source_fueledRun mode pins(source_prepare pre(st_decls st))source_fullEmpty out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BYTES_SUCCESS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`chunks:(num list)list`;`st:state_d`]FULL_PARSECHUNKS_FALSE_RECORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `v:kexpr` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`pre:kdeclaration list`;`st:state_d`;`n:kname`;`v:kexpr`] THEN
  ASM_MESON_TAC[SOURCE_PREPARE_KEEPS;SOURCE_ACTUAL_CACHED_CHECK_DECLS_FUELED]);;
let source_actual_cached_bytes_theorems=[
 "SOURCE_ACTUAL_CACHED_STREAM_SUCCESS",SOURCE_ACTUAL_CACHED_STREAM_SUCCESS;
 "SOURCE_ACTUAL_CACHED_BYTES_SUCCESS",SOURCE_ACTUAL_CACHED_BYTES_SUCCESS;
 "SOURCE_ACTUAL_CACHED_BYTES_FUELED",SOURCE_ACTUAL_CACHED_BYTES_FUELED;
 "SOURCE_ACTUAL_CACHED_BYTES_FALSE_RECORD",SOURCE_ACTUAL_CACHED_BYTES_FALSE_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED BYTES VERIFIED] %s\n%!" name)source_actual_cached_bytes_theorems;;
