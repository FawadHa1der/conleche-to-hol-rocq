(* The two-phase source reference uses the existing parser, committed
   prelude and preparation unchanged. Checker errors retain fold positions;
   frontend errors retain the existing full_failure payload. *)
open Con_leche;;
open Source_lambda;;
open Source_knot;;
open Source_byte_pipeline;;
open Source_split_install;;
let source_split_byte_failure_INDUCT,source_split_byte_failure_RECURSION = define_type
 "source_split_byte_failure = SourceSplitPreludeFailure full_failure | SourceSplitInputFailure full_failure | SourceSplitCheckFailure source_error num";;
let SOURCE_SPLIT_RUN_STREAM = new_definition
 `source_splitRunStream pre r pins chunks=match full_parseChunks chunks with
   INL err -> INL(SourceSplitInputFailure err)
   | INR st -> match source_splitCheckDecls r pins(source_prepare pre(st_decls st)) with
      INL err -> INL(SourceSplitCheckFailure(FST err)(SND err)) | INR out -> INR out`;;
let SOURCE_SPLIT_RUN_BYTES = new_definition
 `source_splitRunBytes r pins chunks=match source_builtinPreludeE with
   INL err -> INL(SourceSplitPreludeFailure err)
   | INR pre -> source_splitRunStream pre r pins chunks`;;
let SOURCE_SPLIT_VERIFIED_BYTES = new_definition
 `source_splitVerifiedBytes pins chunks=source_splitRunBytes(source_core SourceVerified)pins chunks`;;
let SOURCE_SPLIT_STREAM_SUCCESS = prove
 (`!pre r pins chunks out. source_splitRunStream pre r pins chunks=INR out <=>
   ?st. full_parseChunks chunks=INR st /\
     source_splitCheckDecls r pins(source_prepare pre(st_decls st))=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_RUN_STREAM] THEN
  STRUCT_CASES_TAC(ISPEC `full_parseChunks chunks`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";UNWIND_THM1;UNWIND_THM2] THEN
  STRUCT_CASES_TAC(ISPEC `source_splitCheckDecls r pins(source_prepare pre(st_decls a))`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum"]);;
let SOURCE_SPLIT_BYTES_SUCCESS = prove
 (`!r pins chunks out. source_splitRunBytes r pins chunks=INR out <=>
   ?pre st. source_builtinPreludeE=INR pre /\ full_parseChunks chunks=INR st /\
     source_splitCheckDecls r pins(source_prepare pre(st_decls st))=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPLIT_RUN_BYTES] THEN
  STRUCT_CASES_TAC(ISPEC `source_builtinPreludeE`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";SOURCE_SPLIT_STREAM_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_SPLIT_BYTES_ACTUAL_PHASES = prove
 (`!r pins chunks out. source_splitRunBytes r pins chunks=INR out <=>
   ?pre st i pend.
     source_builtinPreludeE=INR pre /\ full_parseChunks chunks=INR st /\
     source_splitInstallFold r pins(0,source_fullEmpty,[])(source_prepare pre(st_decls st))=INR(i,out,pend) /\
     ALL(\pc. source_splitCheckPending r out pc=INR T)pend`,
  REWRITE_TAC[SOURCE_SPLIT_BYTES_SUCCESS;SOURCE_SPLIT_CHECK_DECLS_RUN;SOURCE_SPLIT_PENDING_LIST_RUN] THEN
  MESON_TAC[]);;
let source_split_bytes_theorems=[
 "SOURCE_SPLIT_STREAM_SUCCESS",SOURCE_SPLIT_STREAM_SUCCESS;
 "SOURCE_SPLIT_BYTES_SUCCESS",SOURCE_SPLIT_BYTES_SUCCESS;
 "SOURCE_SPLIT_BYTES_ACTUAL_PHASES",SOURCE_SPLIT_BYTES_ACTUAL_PHASES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT BYTES VERIFIED] %s\n%!" name)source_split_bytes_theorems;;
