(* Stored successful opening supplies the actual canonical raw telescope;
   no additional telescope-shape premise is imposed on accepted blocks. *)
open Con_leche;;
open Source_stored_canonical_domains;;
open Source_recursive_unused_syntax;;
let SOURCE_BOUND_CREST_CANON_READING = prove
 (`!names us ds hs raw crest canon d.
   source_boundVariables(APPEND ds hs) /\ source_nestCrest names us ds hs raw=SOME crest /\
   source_nestCanonCrest names us(LENGTH ds)raw=SOME canon ==>
   source_readAt d crest=source_readAt d canon`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CREST] THEN STRIP_TAC THEN
  SUBGOAL_THEN `crest=source_replaceFVars(source_nestKeyMap ds hs)canon` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPTION_MAP;injectivity "option"];ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV[GSYM SOURCE_READ_ERASURE] THEN
  ASM_SIMP_TAC[SOURCE_ERASE_KEY_MAP] THEN REWRITE_TAC[SOURCE_READ_ERASURE]);;
let SOURCE_OPEN_READING_STRIP = prove
 (`!n e canon d fvs body. source_frame d e /\ source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_readAt d canon=source_readAt d e ==> ?fs tail. source_stripPis n canon=SOME(fs,tail)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_stripPis n(source_readAt d canon)=
    SOME(source_readFields d(MAP source_fvarTypeD fvs),source_readAt(d+n)body)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`n:num`;`e:kexpr`;`d:num`;`fvs:kexpr list`;`body:kexpr`]SOURCE_OPEN_FIELDS_READING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL[`source_readFields d(MAP source_fvarTypeD fvs)`;`source_readAt(d+n)body`]SOURCE_STRIP_MK_PIS) THEN
    ASM_SIMP_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`canon:kexpr`;`d:num`;`0`;
    `source_readFields d(MAP source_fvarTypeD fvs)`;`source_readAt(d+n)body`]SOURCE_STRIP_CLOSE_INVERSE) THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]]);;
let SOURCE_LFP_CTOR_CANON_TELESCOPE = prove
 (`!S D m j cv nf. source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv ==>
   ?canon fs body.
    source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
     (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon /\
    source_stripPis nf canon=SOME(fs,body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_LFP_CTOR_CANON_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `canon:kexpr` ASSUME_TAC) THEN EXISTS_TAC `canon:kexpr` THEN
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
  SUBGOAL_THEN `source_readAt(LENGTH(source_lfpParams D)+source_lfpMembers D)canon=
    source_readAt(LENGTH(source_lfpParams D)+source_lfpMembers D)crest` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_BOUND_CREST_CANON_READING THEN
    MAP_EVERY EXISTS_TAC[`source_lfpNames D`;`MAP LParam(source_lfpLparams D)`;`ds:kexpr list`;`hs:kexpr list`;
     `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?fs body. source_stripPis nf canon=SOME(fs,body)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_READING_STRIP THEN
    MAP_EVERY EXISTS_TAC[`crest:kexpr`;`LENGTH(source_lfpParams D)+source_lfpMembers D`;`fvs:kexpr list`;`result:kexpr`] THEN
    ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;
let source_stored_canonical_telescope_theorems=[
 "SOURCE_BOUND_CREST_CANON_READING",SOURCE_BOUND_CREST_CANON_READING;
 "SOURCE_OPEN_READING_STRIP",SOURCE_OPEN_READING_STRIP;
 "SOURCE_LFP_CTOR_CANON_TELESCOPE",SOURCE_LFP_CTOR_CANON_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CANONICAL TELESCOPE VERIFIED] %s\n%!" name)source_stored_canonical_telescope_theorems;;
