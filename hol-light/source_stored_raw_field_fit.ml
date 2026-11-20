(* Actual original constructor fields coincide with the stored normalized
   row at the least-fixed-point carrier. Installed formers discharge all
   member-prefix equations; no raw-field correspondence is postulated. *)
open Con_leche;;
open Source_stored_carrier_prefix;;
open Source_stored_raw_telescope;;
open Source_stored_level_fields;;
open Source_canonical_field_fit;;
let SOURCE_LFP_STORED_RAW_FIELD_FIT = prove
 (`!S D m j cv nf us cval env phi values opened fs xs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   LENGTH us=LENGTH(source_lfpLparams D) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)values /\
   source_instPisWith(source_nestPhs(LENGTH(source_lfpParams D)))
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME opened /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   (source_spineFit S cval env phi(source_consValues values(\i. st_empty S))(source_readCtorFields(LENGTH(source_lfpParams D))nf opened)xs <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))))fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_LFP_CTOR_CANON_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `canon:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`(X_CHOOSE_THEN `cbody:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`us:klevel list`]
    SOURCE_LFP_CTOR_RAW_SPECIALIZATION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:kexpr`(X_CHOOSE_THEN `ofs:kexpr list`(X_CHOOSE_THEN `obody:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `actual:kexpr=opened` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`cv:constant_val`;`us:klevel list`;`canon:kexpr`]SOURCE_LFP_CTOR_LEVEL_CANON) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_instantiateLevels(source_lfpLparams D)us canon=
    source_replaceApps(source_nestCanonSub(source_lfpNames D)us(LENGTH(source_lfpParams D)))0(LENGTH(source_lfpParams D))opened`
    ASSUME_TAC THENL
   [UNDISCH_TAC `source_nestCanonCrest(source_lfpNames D)us(LENGTH(source_lfpParams D))
      (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME(source_instantiateLevels(source_lfpLparams D)us canon)` THEN
    ASM_REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange opened<=LENGTH(source_lfpParams D) /\ source_bvarBound opened=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN
    MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(source_lfpParams D))`;`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN
    ASM_SIMP_TAC[SOURCE_PHS_SCOPED;LE_REFL;SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN
    ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS;LE_0];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpNames D`;`us:klevel list`;`LENGTH(source_lfpParams D)`;`opened:kexpr`;`nf:num`;
    `ofs:kexpr list`;`obody:kexpr`;`source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S)))`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_consValues values(\i. st_empty S)`;`xs:V list`]SOURCE_CANON_REPLACED_FIELD_FIT) THEN
  REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
      `us:klevel list`;`values:V list`]SOURCE_LFP_CARRIER_FRAME_PREFIX) THEN ASM_REWRITE_TAC[SOURCE_LFP_FRAME];ALL_TAC] THEN
  REWRITE_TAC[GSYM SOURCE_LFP_FRAME] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`us:klevel list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues values(\i. st_empty S)`;`source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))`;`fs:kexpr list`;
    `canon:kexpr`;`cfs:kexpr list`;`cbody:kexpr`;`xs:V list`]SOURCE_LFP_CTOR_LEVEL_FIELDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_PARAMS_FITTED THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_LFP_CARRIER_TYPED THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;
let source_stored_raw_field_fit_theorems=["SOURCE_LFP_STORED_RAW_FIELD_FIT",SOURCE_LFP_STORED_RAW_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RAW FIELD FIT VERIFIED] %s\n%!" name)source_stored_raw_field_fit_theorems;;
