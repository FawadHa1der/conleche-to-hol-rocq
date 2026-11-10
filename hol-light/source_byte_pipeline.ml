(* Full records -> exact preparation -> concrete source declaration fold.
   These operational theorems do not assert the unfinished general-block
   semantic model theorem, and never call the legacy checkDecls frontend. *)
open Con_leche;;
open Source_inference;;
open Source_knot;;
open Source_table_records;;
open Source_table_invariant;;
open Source_full_dispatch;;
open Source_full_invariant;;
open Source_preparation;;
open Source_prelude_bytes;;
open Export_c;;
open Full_false;;
let source_byte_failure_INDUCT,source_byte_failure_RECURSION = define_type
 "source_byte_failure = SourcePreludeFailure full_failure | SourceInputFailure full_failure | SourceCheckFailure source_error";;
let SOURCE_BUILTIN_PRELUDE_E = new_definition
 `source_builtinPreludeE=full_bind(full_parseChunks source_builtinPreludeChunks)(\st. INR(st_decls st))`;;
let SOURCE_RUN_BYTE_STREAM = new_definition
 `source_runByteStream pre r pins chunks=match full_parseChunks chunks with
   INL err -> INL(SourceInputFailure err)
   | INR st -> match source_checkFullFold r pins source_fullEmpty(source_prepare pre(st_decls st)) with
     INL err -> INL(SourceCheckFailure err) | INR out -> INR out`;;
let SOURCE_RUN_BYTES = new_definition
 `source_runBytes r pins chunks=match source_builtinPreludeE with
   INL err -> INL(SourcePreludeFailure err) | INR pre -> source_runByteStream pre r pins chunks`;;
let SOURCE_PURE_BYTE_PIPELINE = new_definition
 `source_pureBytePipeline mode fuel pins chunks=source_runBytes(source_pureKnot mode fuel)pins chunks`;;
let SOURCE_BUILTIN_PRELUDE_SUCCESS = prove
 (`!pre. source_builtinPreludeE=INR pre <=> ?st. full_parseChunks source_builtinPreludeChunks=INR st /\ pre=st_decls st`,
  REWRITE_TAC[SOURCE_BUILTIN_PRELUDE_E;FULL_BIND_EQ;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_BUILTIN_PRELUDE_ERROR = prove
 (`!err. source_builtinPreludeE=INL err <=> full_parseChunks source_builtinPreludeChunks=INL err`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_PRELUDE_E] THEN
  STRUCT_CASES_TAC(ISPEC `full_parseChunks source_builtinPreludeChunks`(cases "sum")) THEN
  REWRITE_TAC[full_bind;distinctness "sum";injectivity "sum"]);;
let SOURCE_BYTE_STREAM_SUCCESS = prove
 (`!pre r pins chunks out. source_runByteStream pre r pins chunks=INR out <=>
   ?st. full_parseChunks chunks=INR st /\ source_checkFullFold r pins source_fullEmpty(source_prepare pre(st_decls st))=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RUN_BYTE_STREAM] THEN
  STRUCT_CASES_TAC(ISPEC `full_parseChunks chunks`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";UNWIND_THM1;UNWIND_THM2] THEN
  STRUCT_CASES_TAC(ISPEC `source_checkFullFold r pins source_fullEmpty(source_prepare pre(st_decls a))`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum"]);;
let SOURCE_BYTES_SUCCESS = prove
 (`!r pins chunks out. source_runBytes r pins chunks=INR out <=>
   ?pre st. source_builtinPreludeE=INR pre /\ full_parseChunks chunks=INR st /\
     source_checkFullFold r pins source_fullEmpty(source_prepare pre(st_decls st))=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RUN_BYTES] THEN
  STRUCT_CASES_TAC(ISPEC `source_builtinPreludeE`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";SOURCE_BYTE_STREAM_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_BYTES_PRELUDE_ERROR = prove
 (`!err r pins chunks. full_parseChunks source_builtinPreludeChunks=INL err ==>
   source_runBytes r pins chunks=INL(SourcePreludeFailure err)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM SOURCE_BUILTIN_PRELUDE_ERROR] THEN SIMP_TAC[SOURCE_RUN_BYTES]);;
let SOURCE_BYTE_STREAM_TABLES = prove
 (`!pre r pins chunks out. source_runByteStream pre r pins chunks=INR out ==> source_fullTablesWF out`,
  REWRITE_TAC[SOURCE_BYTE_STREAM_SUCCESS] THEN MESON_TAC[SOURCE_FULL_FOLD_WF;SOURCE_FULL_EMPTY_TABLES_WF]);;
let SOURCE_BYTES_PROJECTION_REFINEMENT = prove
 (`!r pins chunks out n i. source_runBytes r pins chunks=INR out ==>
   Env_findProj(source_flattenEnv out)n i=source_fullFindProj out n i`,
  REWRITE_TAC[SOURCE_BYTES_SUCCESS] THEN MESON_TAC[SOURCE_FULL_FOLD_PROJECTION_REFINEMENT]);;
let SOURCE_BYTE_STREAM_FALSE_RECORD = prove
 (`!pre r pins chunks out. full_chunksHaveFalseRecords chunks /\ source_runByteStream pre r pins chunks=INR out ==>
   ?st n v. full_parseChunks chunks=INR st /\
     MEM(DeclThm(MK_constant_val n[](EConst falseName[]))v)(source_prepare pre(st_decls st)) /\
     source_checkFullFold r pins source_fullEmpty(source_prepare pre(st_decls st))=INR out`,
  REWRITE_TAC[SOURCE_BYTE_STREAM_SUCCESS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL[`chunks:(num list)list`;`st:state_d`]FULL_PARSECHUNKS_FALSE_RECORDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `v:kexpr` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`st:state_d`;`n:kname`;`v:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_PREPARE_KEEPS THEN ASM_REWRITE_TAC[]);;
let source_byte_pipeline_theorems = [
 "SOURCE_BUILTIN_PRELUDE_SUCCESS",SOURCE_BUILTIN_PRELUDE_SUCCESS;
 "SOURCE_BUILTIN_PRELUDE_ERROR",SOURCE_BUILTIN_PRELUDE_ERROR;
 "SOURCE_BYTE_STREAM_SUCCESS",SOURCE_BYTE_STREAM_SUCCESS;
 "SOURCE_BYTES_SUCCESS",SOURCE_BYTES_SUCCESS;
 "SOURCE_BYTES_PRELUDE_ERROR",SOURCE_BYTES_PRELUDE_ERROR;
 "SOURCE_BYTE_STREAM_TABLES",SOURCE_BYTE_STREAM_TABLES;
 "SOURCE_BYTES_PROJECTION_REFINEMENT",SOURCE_BYTES_PROJECTION_REFINEMENT;
 "SOURCE_BYTE_STREAM_FALSE_RECORD",SOURCE_BYTE_STREAM_FALSE_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BYTE PIPELINE VERIFIED] %s\n%!" name)source_byte_pipeline_theorems;;
