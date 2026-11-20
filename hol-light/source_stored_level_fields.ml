(* Stored constructor field correspondence transported to the actual
   declaration universe instance, retaining the exact frozen field row. *)
open Con_leche;;
open Source_stored_frame_fields;;
open Source_stored_canonical_telescope;;
open Source_ctor_field_levels;;
let SOURCE_LFP_CTOR_LEVEL_CANON = prove
 (`!D cv us canon.
   source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   LENGTH us=LENGTH(source_lfpLparams D) /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon ==>
   source_exprParams(source_lfpLparams D)canon /\
   source_nestCanonCrest(source_lfpNames D)us(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME(source_instantiateLevels(source_lfpLparams D)us canon)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_closedWithParams(source_lfpLparams D)
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RENAMED_CTOR_CLOSED THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CANON_CREST_EXPR_PARAMS THEN
    MAP_EVERY EXISTS_TAC[`source_lfpNames D`;`MAP LParam(source_lfpLparams D)`;`LENGTH(source_lfpParams D)`;
      `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`] THEN
    ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_instantiateLevels(source_lfpLparams D)us
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=
    source_instantiateLevels(cv_lparams cv)us(cv_type cv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_LEVEL_REINSTANTIATE THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpNames D`;`source_lfpLparams D`;`us:klevel list`;`LENGTH(source_lfpParams D)`;
    `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`;`canon:kexpr`]
    SOURCE_CANON_CREST_LEVELS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [MATCH_MP_TAC UC_SUBST_PARAMETER_VECTOR THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_UNIFORM]]);;
let SOURCE_LFP_CTOR_LEVEL_FIELDS = prove
 (`!S D m j cv nf us cval env phi params X fs canon cfs body xs.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   LENGTH us=LENGTH(source_lfpLparams D) /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon /\
   source_stripPis nf canon=SOME(cfs,body) /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)params /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)params)X /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   (source_spineFit S cval env phi(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)params X)
      (source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf
        (source_instantiateLevels(source_lfpLparams D)us canon))xs <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
      (source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)params X)fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_exprParams(source_lfpLparams D)canon` ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`cv:constant_val`;`us:klevel list`;`canon:kexpr`]SOURCE_LFP_CTOR_LEVEL_CANON) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`canon:kexpr`;`nf:num`;`cfs:kexpr list`;`body:kexpr`;`source_lfpLparams D`;`us:klevel list`;
    `LENGTH(source_lfpParams D)+source_lfpMembers D`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)params X`;`xs:V list`]
    SOURCE_CTOR_SPINE_LEVELS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;`canon:kexpr`]
    SOURCE_LFP_CANONICAL_TRANSPORT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2(K ALL_TAC)(MP_TAC o SPECL[`Level_substFn phi(source_lfpLparams D)us`;
    `source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)params X`;
    `LENGTH(source_lfpParams D)+source_lfpMembers D`;`nf:num`;`xs:V list`])) THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`canon:kexpr`;
    `Level_substFn phi(source_lfpLparams D)us`;`params:num->V`;`X:num->V`;`fs:kexpr list`]
    SOURCE_LFP_CTOR_CANON_FIELDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SOURCE_FIELDS_EQUAL_SPINE) THEN
  DISCH_THEN(MP_TAC o SPEC `xs:V list`) THEN MESON_TAC[]);;
let source_stored_level_fields_theorems=[
 "SOURCE_LFP_CTOR_LEVEL_CANON",SOURCE_LFP_CTOR_LEVEL_CANON;
 "SOURCE_LFP_CTOR_LEVEL_FIELDS",SOURCE_LFP_CTOR_LEVEL_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LEVEL FIELDS VERIFIED] %s\n%!" name)source_stored_level_fields_theorems;;
