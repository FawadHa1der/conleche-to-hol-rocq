(* Actual byte parsing and preparation feed the source checker model. This
   theorem's syntactic scope permits ordinary declarations and pinned primitive
   blocks; arbitrary generated recursors remain outside this model theorem.
   In particular the default pinned prelude contains And and Bool, whose
   general blocks are not covered yet: source_builtinByteScope has not been
   discharged for that prelude. These wrappers are conditional interfaces,
   not an unconditional default-pipeline capstone. *)
open Con_leche;;
open Source_builtin_rejection;;
open Source_byte_pipeline;;
let SOURCE_BUILTIN_PREPARED = new_definition
 `source_builtinPrepared pre chunks <=> !st. full_parseChunks chunks=INR st ==>
   ALL source_builtinDecl(source_prepare pre(st_decls st))`;;
let SOURCE_BUILTIN_BYTE_SCOPE = new_definition
 `source_builtinByteScope chunks <=> !pre. source_builtinPreludeE=INR pre ==> source_builtinPrepared pre chunks`;;
let SOURCE_BUILTIN_PREPARED_SUFFICIENT = prove
 (`!pre chunks. ALL source_builtinDecl pre /\
   (!st. full_parseChunks chunks=INR st ==> ALL source_builtinDecl(st_decls st)) ==>
   source_builtinPrepared pre chunks`,
  REWRITE_TAC[SOURCE_BUILTIN_PREPARED] THEN MESON_TAC[SOURCE_PREPARE_PROPERTY]);;
let SOURCE_BUILTIN_BYTE_STREAM_MODEL = prove
 (`!S pre mode fuel pins chunks out. SetTheory S /\ source_verifiedChecks mode /\ source_builtinPrepared pre chunks /\
   source_runByteStream pre(source_pureKnot mode fuel)pins chunks=INR out ==>
   EnvModel S(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_BUILTIN_PREPARED;SOURCE_BYTE_STREAM_SUCCESS] THEN MESON_TAC[SOURCE_BUILTIN_INITIAL_MODEL]);;
let SOURCE_BUILTIN_BYTES_MODEL = prove
 (`!S mode fuel pins chunks out. SetTheory S /\ source_verifiedChecks mode /\ source_builtinByteScope chunks /\
   source_pureBytePipeline mode fuel pins chunks=INR out ==> EnvModel S(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_BUILTIN_BYTE_SCOPE;SOURCE_BUILTIN_PREPARED;SOURCE_PURE_BYTE_PIPELINE;SOURCE_BYTES_SUCCESS] THEN
  MESON_TAC[SOURCE_BUILTIN_INITIAL_MODEL]);;
let SOURCE_BUILTIN_BYTE_STREAM_FALSE = prove
 (`!S pre mode fuel pins chunks out. SetTheory S /\ source_verifiedChecks mode /\ source_builtinPrepared pre chunks /\
   full_chunksHaveFalseRecords chunks ==> ~(source_runByteStream pre(source_pureKnot mode fuel)pins chunks=INR out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_PREPARED] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`pre:kdeclaration list`;`source_pureKnot mode fuel`;`pins:nat_pin_set list`;`chunks:(num list)list`;`out:source_full_env`]
   SOURCE_BYTE_STREAM_FALSE_RECORD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:state_d`(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `v:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`source_prepare pre(st_decls st)`;`S:st_ops`;`mode:source_mode`;`fuel:num`;`pins:nat_pin_set list`;
   `MK_constant_val n[](EConst falseName[])`;`v:kexpr`;`out:source_full_env`]SOURCE_BUILTIN_INITIAL_FALSE_DECL) THEN
  ASM_REWRITE_TAC[cv_type] THEN ASM_MESON_TAC[]);;
let SOURCE_BUILTIN_BYTES_FALSE = prove
 (`!S mode fuel pins chunks out. SetTheory S /\ source_verifiedChecks mode /\ source_builtinByteScope chunks /\
   full_chunksHaveFalseRecords chunks ==> ~(source_pureBytePipeline mode fuel pins chunks=INR out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_BYTE_SCOPE;SOURCE_PURE_BYTE_PIPELINE;SOURCE_BYTES_SUCCESS] THEN
  STRIP_TAC THEN DISCH_THEN(X_CHOOSE_THEN `pre:kdeclaration list`(X_CHOOSE_THEN `st:state_d` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_builtinPrepared pre chunks` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`pre:kdeclaration list`;`mode:source_mode`;`fuel:num`;`pins:nat_pin_set list`;
   `chunks:(num list)list`;`out:source_full_env`]SOURCE_BUILTIN_BYTE_STREAM_FALSE) THEN
  ASM_REWRITE_TAC[SOURCE_BYTE_STREAM_SUCCESS] THEN ASM_MESON_TAC[]);;
let SOURCE_BUILTIN_BYTES_MODEL_FROM_CORE = prove
 (`!C mode fuel pins chunks out. SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\ source_builtinByteScope chunks /\
   source_pureBytePipeline mode fuel pins chunks=INR out ==> EnvModel(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_BUILTIN_BYTES_MODEL]);;
let SOURCE_BUILTIN_BYTES_FALSE_FROM_CORE = prove
 (`!C mode fuel pins chunks out. SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\ source_builtinByteScope chunks /\
   full_chunksHaveFalseRecords chunks ==> ~(source_pureBytePipeline mode fuel pins chunks=INR out)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_BUILTIN_BYTES_FALSE]);;
let source_builtin_bytes_theorems = [
 "SOURCE_BUILTIN_PREPARED_SUFFICIENT",SOURCE_BUILTIN_PREPARED_SUFFICIENT;
 "SOURCE_BUILTIN_BYTE_STREAM_MODEL",SOURCE_BUILTIN_BYTE_STREAM_MODEL;
 "SOURCE_BUILTIN_BYTES_MODEL",SOURCE_BUILTIN_BYTES_MODEL;
 "SOURCE_BUILTIN_BYTE_STREAM_FALSE",SOURCE_BUILTIN_BYTE_STREAM_FALSE;
 "SOURCE_BUILTIN_BYTES_FALSE",SOURCE_BUILTIN_BYTES_FALSE;
 "SOURCE_BUILTIN_BYTES_MODEL_FROM_CORE",SOURCE_BUILTIN_BYTES_MODEL_FROM_CORE;
 "SOURCE_BUILTIN_BYTES_FALSE_FROM_CORE",SOURCE_BUILTIN_BYTES_FALSE_FROM_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN BYTES VERIFIED] %s\n%!" name)source_builtin_bytes_theorems;;
