(* The actual checked raw constructor return reads exactly the stored
   result row at the installed carrier. The return guard supplies its
   member head and parameter prefix; former values supply the hole law. *)
open Con_leche;;
open Source_stored_raw_field_fit;;
open Source_stored_level_results;;
open Source_canonical_replaced_results;;
open Source_stored_ctor_return_guards;;
open Source_universe_ctor_metadata;;
let SOURCE_LFP_STORED_RAW_RESULT_VALUES = prove
 (`!S D m j cv nf us cval env phi values opened xs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnGuard D m cv nf /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   LENGTH us=LENGTH(source_lfpLparams D) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)values /\
   source_instPisWith(source_nestPhs(LENGTH(source_lfpParams D)))
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME opened /\ LENGTH(xs:V list)=nf ==>
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues values(\i. st_empty S))))
    (source_drop(LENGTH(source_lfpParams D))(source_readCtorResults(LENGTH(source_lfpParams D))nf opened))=
   MAP(\a. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)a(Level_substFn phi(source_lfpLparams D)us)
    (source_consValues xs(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))))))
    (source_getDefault(source_lfpResults D m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_LFP_CTOR_CANON_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `canon:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`(X_CHOOSE_THEN `cbody:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ASSUME `source_lfpCtorReturnGuard D m cv nf`) THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD] THEN
  DISCH_THEN(CONJUNCTS_THEN2(K ALL_TAC)(X_CHOOSE_THEN `support:kenv`(X_CHOOSE_THEN `name:kname`
    (X_CHOOSE_THEN `ni:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_nameNodup(cv_lparams cv)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`LENGTH(source_lfpParams D)`;`ni:num`;`cv:constant_val`;`nf:num`;`us:klevel list`]
    SOURCE_INSTANTIATED_CTOR_INDEX_PARTS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fields:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `actual:kexpr`(X_CHOOSE_THEN `ofs:kexpr list`
      (X_CHOOSE_THEN `obody:kexpr` STRIP_ASSUME_TAC))))))) THEN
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
    ASM_SIMP_TAC[SOURCE_PHS_SCOPED;LE_REFL;SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpNames D`;`us:klevel list`;`LENGTH(source_lfpParams D)`;`opened:kexpr`;`nf:num`;
    `ofs:kexpr list`;`obody:kexpr`;`source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S)))`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_consValues values(\i. st_empty S)`;`xs:V list`;`name:kname`;`m:num`]SOURCE_CANON_REPLACED_RESULT_VALUES) THEN
  REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
      `us:klevel list`;`values:V list`]SOURCE_LFP_CARRIER_FRAME_PREFIX) THEN ASM_REWRITE_TAC[SOURCE_LFP_FRAME];ALL_TAC] THEN
  REWRITE_TAC[GSYM SOURCE_LFP_FRAME] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`us:klevel list`;
    `canon:kexpr`;`cfs:kexpr list`;`cbody:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_consValues xs(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))))`]
    SOURCE_LFP_CTOR_LEVEL_RESULT_VALUES) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_stored_raw_result_values_theorems=["SOURCE_LFP_STORED_RAW_RESULT_VALUES",SOURCE_LFP_STORED_RAW_RESULT_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RAW RESULT VALUES VERIFIED] %s\n%!" name)source_stored_raw_result_values_theorems;;
