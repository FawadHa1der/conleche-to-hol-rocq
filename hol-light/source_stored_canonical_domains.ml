(* The stored normalized field table agrees with the actual canonical raw
   constructor at every primitive candidate tuple. The proof uses the
   persisted per-domain reading certificate, never inversion of Pi values. *)
open Con_leche;;
open Source_stored_ctor_syntax;;
open Source_crest_field_reading;;
open Source_crest_bindings;;
let SOURCE_BOUND_CREST_CANON_FIELDS = prove
 (`!names us ds hs raw crest canon d nf.
   source_boundVariables(APPEND ds hs) /\ source_nestCrest names us ds hs raw=SOME crest /\
   source_nestCanonCrest names us(LENGTH ds)raw=SOME canon ==>
   source_readCtorFields d nf crest=source_readCtorFields d nf canon`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CREST] THEN STRIP_TAC THEN
  SUBGOAL_THEN `crest=source_replaceFVars(source_nestKeyMap ds hs)canon` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPTION_MAP;injectivity "option"];ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV[GSYM SOURCE_READ_CTOR_ERASE] THEN
  ASM_SIMP_TAC[SOURCE_ERASE_KEY_MAP] THEN REWRITE_TAC[SOURCE_READ_CTOR_ERASE]);;
let SOURCE_LFP_CTOR_CANON_EXISTS = prove
 (`!S D m j cv nf. source_lfpCtorDomain S D m j cv nf ==>
   ?canon. source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon`,
  REWRITE_TAC[SOURCE_LFP_CTOR_DOMAIN;SOURCE_NEST_CREST;SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]);;
let SOURCE_LFP_CTOR_CANON_FIELDS = prove
 (`!S D m j cv nf canon phi params X fs.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon /\
   source_lfpParamSat S D phi params /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   source_fieldsEqual S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpFrame S D phi params X)
    fs(source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon)`,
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
  SUBGOAL_THEN `source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf crest=
    source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_CREST_CANON_FIELDS THEN
    MAP_EVERY EXISTS_TAC[`source_lfpNames D`;`MAP LParam(source_lfpLparams D)`;`ds:kexpr list`;`hs:kexpr list`;
     `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf crest=
   source_readFields(LENGTH(source_lfpParams D)+source_lfpMembers D)(MAP source_fvarTypeD fvs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPENED_CTOR_FIELDS THEN EXISTS_TAC `result:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[]);;
let source_stored_canonical_domains_theorems=[
 "SOURCE_BOUND_CREST_CANON_FIELDS",SOURCE_BOUND_CREST_CANON_FIELDS;
 "SOURCE_LFP_CTOR_CANON_EXISTS",SOURCE_LFP_CTOR_CANON_EXISTS;
 "SOURCE_LFP_CTOR_CANON_FIELDS",SOURCE_LFP_CTOR_CANON_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CANONICAL DOMAINS VERIFIED] %s\n%!" name)source_stored_canonical_domains_theorems;;
