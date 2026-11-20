(* The persisted successful constructor opening yields the original raw
   declaration telescope at the actual class universe instance. *)
open Con_leche;;
open Source_canonical_raw_telescope;;
open Source_variable_telescope;;
open Source_ctor_level_renaming;;
open Source_canonical_level_replacement;;
let SOURCE_CANON_CREST_RAW_TELESCOPE = prove
 (`!names us np cty canon nf fs body.
   source_nestCanonCrest names us np cty=SOME canon /\ source_stripPis nf canon=SOME(fs,body) ==>
   ?opened fields result. source_instPisWith(source_nestPhs np)cty=SOME opened /\
    source_stripPis nf opened=SOME(fields,result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP_SOME] THEN STRIP_TAC THEN
  EXISTS_TAC `a:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_STRIP_CANON_REPLACE_INVERSE THEN
  MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`np:num`;`0`;`np:num`;`fs:kexpr list`;`body:kexpr`] THEN
  ASM_MESON_TAC[]);;
let SOURCE_LFP_CTOR_RAW_SPECIALIZATION = prove
 (`!S D m j cv nf us.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   LENGTH us=LENGTH(source_lfpLparams D) ==>
   ?opened fields result.
    source_instPisWith(source_nestPhs(LENGTH(source_lfpParams D)))
     (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME opened /\
    source_stripPis nf opened=SOME(fields,result)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_LFP_CTOR_CANON_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `canon:kexpr`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`source_lfpNames D`;`MAP LParam(source_lfpLparams D)`;`LENGTH(source_lfpParams D)`;
    `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`;
    `canon:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`]SOURCE_CANON_CREST_RAW_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `fields:kexpr list`(X_CHOOSE_THEN `result:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_instantiateLevels(source_lfpLparams D)us
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=
    source_instantiateLevels(cv_lparams cv)us(cv_type cv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_LEVEL_REINSTANTIATE THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`source_instantiateLevels(source_lfpLparams D)us opened`;
    `MAP(source_instantiateLevels(source_lfpLparams D)us)fields`;
    `source_instantiateLevels(source_lfpLparams D)us result`] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`source_nestPhs(LENGTH(source_lfpParams D))`;
      `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`;
      `opened:kexpr`;`source_lfpLparams D`;`us:klevel list`]SOURCE_LEVELS_INST_PIS) THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_NEST_PHS];
    MATCH_MP_TAC SOURCE_LEVELS_STRIP_PIS THEN ASM_REWRITE_TAC[]]);;
let SOURCE_LFP_CTOR_RAW_PARTS = prove
 (`!S D m j cv nf us.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   LENGTH us=LENGTH(source_lfpLparams D) ==>
   ?ps raw fields result.
    source_stripPis(LENGTH(source_lfpParams D))(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME(ps,raw) /\
    source_stripPis nf raw=SOME(fields,result)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`us:klevel list`]
    SOURCE_LFP_CTOR_RAW_SPECIALIZATION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`source_nestPhs(LENGTH(source_lfpParams D))`;
    `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`opened:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`]
    SOURCE_VARIABLE_SPECIALIZED_TELESCOPE) THEN
  ASM_REWRITE_TAC[SOURCE_NEST_PHS;LENGTH_MAP;LENGTH_LIST_OF_SEQ;ALL_MAP;o_DEF] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_stored_raw_telescope_theorems=[
 "SOURCE_CANON_CREST_RAW_TELESCOPE",SOURCE_CANON_CREST_RAW_TELESCOPE;
 "SOURCE_LFP_CTOR_RAW_SPECIALIZATION",SOURCE_LFP_CTOR_RAW_SPECIALIZATION;
 "SOURCE_LFP_CTOR_RAW_PARTS",SOURCE_LFP_CTOR_RAW_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RAW TELESCOPE VERIFIED] %s\n%!" name)source_stored_raw_telescope_theorems;;
