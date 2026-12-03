(* Persistent successful constructor normalization recovers the original
   literal telescope, without requiring a separate declaration-shape witness. *)
open Con_leche;;
open Source_stored_raw_telescope;;
open Source_level_support;;
let SOURCE_LFP_CTOR_LITERAL_TELESCOPE = prove
 (`!S D m j cv nf.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_nameNodup(source_lfpLparams D) /\ cv_lparams cv=source_lfpLparams D ==>
   ?ps fs body. cv_type cv=source_mkPis(APPEND ps fs)body /\
    LENGTH ps=LENGTH(source_lfpParams D) /\ LENGTH fs=nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_exprParams(cv_lparams cv)(cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)=cv_type cv`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `cv_lparams cv=source_lfpLparams D`)] THEN
    ASM_SIMP_TAC[SOURCE_INSTANTIATE_LEVELS_LEGACY;LENGTH_MAP;SOURCE_EXPR_IDENTITY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
    `MAP LParam(source_lfpLparams D)`]SOURCE_LFP_CTOR_RAW_PARTS) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`
    (X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`] THEN
  MP_TAC(SPECL[`LENGTH(source_lfpParams D)`;`cv_type cv`;`ps:kexpr list`;`raw:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  MP_TAC(SPECL[`nf:num`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[SOURCE_MK_PIS_APPEND] THEN MESON_TAC[]);;
let source_stored_literal_telescope_theorems=["SOURCE_LFP_CTOR_LITERAL_TELESCOPE",SOURCE_LFP_CTOR_LITERAL_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LITERAL TELESCOPE VERIFIED] %s\n%!" name)source_stored_literal_telescope_theorems;;
