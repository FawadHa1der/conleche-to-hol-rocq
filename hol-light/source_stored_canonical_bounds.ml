(* The recorded raw crest closes within the actual parameter/member prefix;
   this scope fact is independent of any candidate carrier law. *)
open Con_leche;;
open Source_closed_reading_bounds;;
open Source_stored_canonical_telescope;;
open Source_stored_canonical_domains;;
open Source_stored_ctor_syntax;;
open Source_crest_bindings;;
open Source_closed_field_telescope;;
open Source_constructor_reading_parts;;
let SOURCE_LFP_CANONICAL_READING_BOUNDS = prove
 (`!S D m j cv nf canon.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon ==>
   source_fvarRange(source_readAt(LENGTH(source_lfpParams D)+source_lfpMembers D)canon)=0 /\
   source_bvarBound(source_readAt(LENGTH(source_lfpParams D)+source_lfpMembers D)canon)<=LENGTH(source_lfpParams D)+source_lfpMembers D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpCtorDomain S D m j cv nf` THEN REWRITE_TAC[SOURCE_LFP_CTOR_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list`(X_CHOOSE_THEN `hs:kexpr list`(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_frame(LENGTH(source_lfpParams D)+source_lfpMembers D)crest` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_frame(LENGTH(APPEND(ds:kexpr list)hs))crest` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_CREST_FRAME THEN
      MAP_EVERY EXISTS_TAC[`source_lfpNames D`;`MAP LParam(source_lfpLparams D)`;
       `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`] THEN
      ASM_REWRITE_TAC[GSYM SOURCE_LFP_MEMBERS;SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN
      UNDISCH_TAC `source_lfpCtorRawSyntax cv` THEN
      REWRITE_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS] THEN SIMP_TAC[LE_0];
      ASM_REWRITE_TAC[LENGTH_APPEND]];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt(LENGTH(source_lfpParams D)+source_lfpMembers D)crest=
    source_readAt(LENGTH(source_lfpParams D)+source_lfpMembers D)canon` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_CREST_CANON_READING THEN
    MAP_EVERY EXISTS_TAC[`source_lfpNames D`;`MAP LParam(source_lfpLparams D)`;`ds:kexpr list`;`hs:kexpr list`;
     `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_FRAMED_READING_BOUNDS]);;
let SOURCE_LFP_CANONICAL_ROW_BOUNDS = prove
 (`!S D m j cv nf canon.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon ==>
   source_rawTelescopeBounds 0(LENGTH(source_lfpParams D)+source_lfpMembers D)
    (source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon) /\
   ALL(\a. source_fvarRange a=0 /\ source_bvarBound a<=(LENGTH(source_lfpParams D)+source_lfpMembers D)+nf)
    (source_readCtorResults(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]SOURCE_LFP_CTOR_CANON_TELESCOPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `actual:kexpr`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `actual:kexpr=canon` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`canon:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt(LENGTH(source_lfpParams D)+source_lfpMembers D)canon=
   source_mkPis(source_closedFields(LENGTH(source_lfpParams D)+source_lfpMembers D)0 fs)
    (source_closeN(LENGTH(source_lfpParams D)+source_lfpMembers D)nf body)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis fs body=canon`)] THEN
    ASM_REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSE_MK_PIS;ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_stripPis nf(source_readAt(LENGTH(source_lfpParams D)+source_lfpMembers D)canon)=
   SOME(source_closedFields(LENGTH(source_lfpParams D)+source_lfpMembers D)0 fs,
    source_closeN(LENGTH(source_lfpParams D)+source_lfpMembers D)nf body)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_STRIP_MK_PIS;SOURCE_CLOSED_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`canon:kexpr`;`LENGTH(source_lfpParams D)+source_lfpMembers D`;`nf:num`;
   `source_closedFields(LENGTH(source_lfpParams D)+source_lfpMembers D)0 fs`;
   `source_closeN(LENGTH(source_lfpParams D)+source_lfpMembers D)nf body`]SOURCE_READ_CTOR_PREFIX_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CANONICAL_READING_BOUNDS];
   ASM_REWRITE_TAC[SOURCE_READ_CTOR_FIELDS;SOURCE_READ_CTOR_RESULTS;SOURCE_READ_CTOR_PARTS;FST;SND]]);;
let source_stored_canonical_bounds_theorems=["SOURCE_LFP_CANONICAL_READING_BOUNDS",SOURCE_LFP_CANONICAL_READING_BOUNDS;"SOURCE_LFP_CANONICAL_ROW_BOUNDS",SOURCE_LFP_CANONICAL_ROW_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CANONICAL BOUNDS VERIFIED] %s\n%!" name)source_stored_canonical_bounds_theorems;;
