(* Recover the literal constructor witness from its actual frozen LFP row.
   This reverses the checked canonical-field equalities, without inverting
   semantic Pi values or restricting recursive or erased constructors. *)
open Con_leche;;
open Source_former_parameters;;
open Source_stored_raw_telescope;;
open Source_stored_ctor_syntax;;
open Source_declaration_checks;;
open Source_constants;;
open Source_stored_literal_field_fit;;
open Source_stored_raw_field_fit;;
open Source_stored_raw_parameter_fit;;
open Source_stored_ctor_parameters;;
open Source_ctor_parameter_parts;;
open Source_literal_canonical_fields;;
open Source_rule_prefix_fit;;
let SOURCE_LFP_PROJECTION_LITERAL_FIT = prove
 (`!S D m j cv nf us cval env phi ps rawfs body values xs fs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   cv_type cv=source_mkPis(APPEND ps rawfs)body /\ LENGTH ps=LENGTH(source_lfpParams D) /\
   LENGTH rawfs=nf /\ LENGTH values=LENGTH ps /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)values /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))))fs xs ==>
   source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(APPEND ps rawfs)(APPEND values xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_PARAM_LAW];ALL_TAC] THEN
  SUBGOAL_THEN `source_formerParameters(LENGTH(source_lfpParams D))cv=ps` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_PARAMETER_FIELDS THEN EXISTS_TAC `source_mkPis rawfs body` THEN
    REWRITE_TAC[GSYM(ASSUME `LENGTH(ps:kexpr list)=LENGTH(source_lfpParams D)`);
      ASSUME `cv_type cv=source_mkPis(APPEND ps rawfs)body`;SOURCE_MK_PIS_APPEND;SOURCE_STRIP_MK_PIS];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)ps values` ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpCtorParamLaw S D cv cval env` THEN
    REWRITE_TAC[SOURCE_LFP_CTOR_PARAM_LAW] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL[
      `Level_substFn phi(source_lfpLparams D)us`;`values:V list`])) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`us:klevel list`]
    SOURCE_LFP_CTOR_RAW_SPECIALIZATION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `ofs:kexpr list`(X_CHOOSE_THEN `obody:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_spineFit S cval env phi(source_consValues values(\i. st_empty S))
    (source_readCtorFields(LENGTH(source_lfpParams D))nf opened)xs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`us:klevel list`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`values:V list`;
      `opened:kexpr`;`fs:kexpr list`;`xs:V list`]SOURCE_LFP_STORED_RAW_FIELD_FIT) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)
    (source_consValues values(\i. st_empty S))rawfs xs` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ps:kexpr list`;`rawfs:kexpr list`;`body:kexpr`;`cv_lparams cv`;`us:klevel list`;
      `opened:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `source_consValues(values:V list)(\i. st_empty S)`;`xs:V list`]SOURCE_LITERAL_CANONICAL_FIELD_FIT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME `cv_type cv=source_mkPis(APPEND ps rawfs)body`)] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];
      ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`ps:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `Level_substFn phi(source_lfpLparams D)us`;`\i:num. st_empty S`;`rawfs:kexpr list`;
    `values:V list`;`xs:V list`]SOURCE_SPINE_FIT_APPEND) THEN ASM_REWRITE_TAC[]);;
let source_projection_raw_carrier_fit_theorems=[
 "SOURCE_LFP_PROJECTION_LITERAL_FIT",SOURCE_LFP_PROJECTION_LITERAL_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION RAW CARRIER FIT VERIFIED] %s\n%!" name)source_projection_raw_carrier_fit_theorems;;
