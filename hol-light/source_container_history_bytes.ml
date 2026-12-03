(* The unrestricted native-history model is connected to the existing
   byte parser, committed prelude, exact preparation and source fold.
   No source_builtinByteScope or generated-block callback occurs here. *)
open Con_leche;;
open Checker_foundation;;
open Source_lambda;;
open Source_knot;;
open Source_byte_pipeline;;
open Source_container_history_initial;;
open Source_container_history_rejection;;
let SOURCE_VERIFIED_BYTE_PIPELINE = new_definition
 `source_verifiedBytePipeline pins chunks=
   source_pureBytePipeline SourceVerified source_checkFuel pins chunks`;;
let SOURCE_CONTAINER_BYTE_STREAM_MODEL = prove
 (`!S pre mode pins chunks out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_runByteStream pre(source_core mode)pins chunks=INR out ==>
   EnvModel S(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_BYTE_STREAM_SUCCESS] THEN MESON_TAC[SOURCE_CONTAINER_INITIAL_MODEL]);;
let SOURCE_CONTAINER_BYTES_MODEL = prove
 (`!S mode pins chunks out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_pureBytePipeline mode source_checkFuel pins chunks=INR out ==>
   EnvModel S(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_PURE_BYTE_PIPELINE;GSYM SOURCE_CORE;SOURCE_BYTES_SUCCESS] THEN
  MESON_TAC[SOURCE_CONTAINER_INITIAL_MODEL]);;
let SOURCE_CONTAINER_BYTES_KNOT = prove
 (`!S mode pins chunks out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_pureBytePipeline mode source_checkFuel pins chunks=INR out ==>
   ?cval. !phi fuel checks. source_verifiedChecks checks ==>
     source_callsSound S cval(source_flattenEnv out)phi(source_pureKnot checks fuel)`,
  REWRITE_TAC[SOURCE_PURE_BYTE_PIPELINE;GSYM SOURCE_CORE;SOURCE_BYTES_SUCCESS] THEN
  MESON_TAC[SOURCE_CONTAINER_INITIAL_KNOT]);;
let SOURCE_CONTAINER_BYTE_STREAM_FALSE = prove
 (`!S pre mode pins chunks out.
   SetTheory S /\ source_verifiedChecks mode /\ full_chunksHaveFalseRecords chunks ==>
   ~(source_runByteStream pre(source_core mode)pins chunks=INR out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`pre:kdeclaration list`;`source_core mode`;`pins:nat_pin_set list`;
    `chunks:(num list)list`;`out:source_full_env`]SOURCE_BYTE_STREAM_FALSE_RECORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:state_d`(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `v:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`S:st_ops`;`mode:source_mode`;`pins:nat_pin_set list`;
    `source_prepare pre(st_decls st)`;`MK_constant_val n[](EConst falseName[])`;
    `v:kexpr`;`out:source_full_env`]SOURCE_CONTAINER_INITIAL_FALSE_DECL) THEN
  ASM_REWRITE_TAC[cv_type]);;
let SOURCE_CONTAINER_BYTES_FALSE = prove
 (`!S mode pins chunks out.
   SetTheory S /\ source_verifiedChecks mode /\ full_chunksHaveFalseRecords chunks ==>
   ~(source_pureBytePipeline mode source_checkFuel pins chunks=INR out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PURE_BYTE_PIPELINE;GSYM SOURCE_CORE;SOURCE_BYTES_SUCCESS] THEN
  STRIP_TAC THEN DISCH_THEN(X_CHOOSE_THEN `pre:kdeclaration list`(X_CHOOSE_THEN `st:state_d` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`S:st_ops`;`pre:kdeclaration list`;`mode:source_mode`;`pins:nat_pin_set list`;
    `chunks:(num list)list`;`out:source_full_env`]SOURCE_CONTAINER_BYTE_STREAM_FALSE) THEN
  ASM_REWRITE_TAC[SOURCE_BYTE_STREAM_SUCCESS] THEN ASM_MESON_TAC[]);;
let SOURCE_CONTAINER_BYTES_MODEL_FROM_CORE = prove
 (`!C mode pins chunks out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_pureBytePipeline mode source_checkFuel pins chunks=INR out ==>
   EnvModel(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_CONTAINER_BYTES_MODEL]);;
let SOURCE_CONTAINER_BYTES_FALSE_FROM_CORE = prove
 (`!C mode pins chunks out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\ full_chunksHaveFalseRecords chunks ==>
   ~(source_pureBytePipeline mode source_checkFuel pins chunks=INR out)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_CONTAINER_BYTES_FALSE]);;
let SOURCE_CONTAINER_VERIFIED_BYTES_MODEL_FROM_CORE = prove
 (`!C pins chunks out.
   SetTheoryCore(C:V set_core) /\ source_verifiedBytePipeline pins chunks=INR out ==>
   EnvModel(ST_ops C)(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_VERIFIED_BYTE_PIPELINE] THEN
  MESON_TAC[SOURCE_CONTAINER_BYTES_MODEL_FROM_CORE;SOURCE_VERIFIED_CHECKS]);;
let SOURCE_CONTAINER_VERIFIED_BYTES_FALSE_FROM_CORE = prove
 (`!C pins chunks out.
   SetTheoryCore(C:V set_core) /\ full_chunksHaveFalseRecords chunks ==>
   ~(source_verifiedBytePipeline pins chunks=INR out)`,
  REWRITE_TAC[SOURCE_VERIFIED_BYTE_PIPELINE] THEN
  MESON_TAC[SOURCE_CONTAINER_BYTES_FALSE_FROM_CORE;SOURCE_VERIFIED_CHECKS]);;
let source_container_history_bytes_theorems=[
 "SOURCE_CONTAINER_BYTE_STREAM_MODEL",SOURCE_CONTAINER_BYTE_STREAM_MODEL;
 "SOURCE_CONTAINER_BYTES_MODEL",SOURCE_CONTAINER_BYTES_MODEL;
 "SOURCE_CONTAINER_BYTES_KNOT",SOURCE_CONTAINER_BYTES_KNOT;
 "SOURCE_CONTAINER_BYTE_STREAM_FALSE",SOURCE_CONTAINER_BYTE_STREAM_FALSE;
 "SOURCE_CONTAINER_BYTES_FALSE",SOURCE_CONTAINER_BYTES_FALSE;
 "SOURCE_CONTAINER_BYTES_MODEL_FROM_CORE",SOURCE_CONTAINER_BYTES_MODEL_FROM_CORE;
 "SOURCE_CONTAINER_BYTES_FALSE_FROM_CORE",SOURCE_CONTAINER_BYTES_FALSE_FROM_CORE;
 "SOURCE_CONTAINER_VERIFIED_BYTES_MODEL_FROM_CORE",SOURCE_CONTAINER_VERIFIED_BYTES_MODEL_FROM_CORE;
 "SOURCE_CONTAINER_VERIFIED_BYTES_FALSE_FROM_CORE",SOURCE_CONTAINER_VERIFIED_BYTES_FALSE_FROM_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER BYTES VERIFIED] %s\n%!" name)source_container_history_bytes_theorems;;
