(* The residual computed by guarded iota checking reads the exact frozen
   constructor result vector at the same runtime parameters and fields. *)
open Con_leche;;
open Source_fire_residual_values;;
open Source_stored_raw_result_values;;
open Source_canonical_result_values;;
open Source_rule_split;;
let SOURCE_LFP_FIRED_RESULT_VALUES = prove
 (`!S D m j cv nf us cval env phi d rho margs residual values xs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnGuard D m cv nf /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   LENGTH margs=LENGTH(source_lfpParams D)+nf /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)margs /\
   source_piResidual margs(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME residual /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams D))margs) /\
   xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop(LENGTH(source_lfpParams D))margs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)values ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop(LENGTH(source_lfpParams D))(getAppArgs residual))=
   MAP(\a. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)a(Level_substFn phi(source_lfpLparams D)us)
    (source_consValues xs(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))))))
    (source_getDefault(source_lfpResults D m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_lfpCtorReturnGuard D m cv nf`) THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `support:kenv`(X_CHOOSE_THEN `name:kname`
    (X_CHOOSE_THEN `ni:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_nameNodup(cv_lparams cv)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`LENGTH(source_lfpParams D)`;`ni:num`;`cv:constant_val`;`nf:num`;`us:klevel list`]
    SOURCE_INSTANTIATED_CTOR_INDEX_PARTS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fs:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `canonical:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`
      (X_CHOOSE_THEN `cbody:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=nf /\
   MAP(\a. interp S cval env(source_readAt d a)phi rho)margs=APPEND values xs` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`margs:kexpr list`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_RULE_SPLIT_COUNTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP;GSYM MAP_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt d a)phi rho)
     (source_drop(LENGTH(source_lfpParams D))(getAppArgs residual))=
    MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues values(\i. st_empty S))))
      (source_drop(LENGTH(source_lfpParams D))(getAppArgs body))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`LENGTH(source_lfpParams D)`;
      `ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;`margs:kexpr list`;`residual:kexpr`;
      `LENGTH(source_lfpParams D)`;`name:kname`;`us:klevel list`;`d:num`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`\i:num. st_empty S`]
      SOURCE_RESIDUAL_RAW_INDEX_VALUES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND];ALL_TAC] THEN
    REWRITE_TAC[ASSUME `MAP(\a. interp S cval env(source_readAt d a)phi rho)margs=APPEND values xs`;
      SOURCE_CONS_VALUES_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues values(\i. st_empty S))))
    (source_drop(LENGTH(source_lfpParams D))(source_readCtorResults(LENGTH(source_lfpParams D))nf canonical))=
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues values(\i. st_empty S))))
    (source_drop(LENGTH(source_lfpParams D))(getAppArgs body))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CANONICAL_RAW_INDEX_VALUES THEN
    MAP_EVERY EXISTS_TAC[`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`ps:kexpr list`;`raw:kexpr`;
      `fs:kexpr list`;`name:kname`;`us:klevel list`] THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`us:klevel list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`values:V list`;`canonical:kexpr`;`xs:V list`]
    SOURCE_LFP_STORED_RAW_RESULT_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;
let source_fired_stored_results_theorems=["SOURCE_LFP_FIRED_RESULT_VALUES",SOURCE_LFP_FIRED_RESULT_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIRED STORED RESULTS VERIFIED] %s\n%!" name)source_fired_stored_results_theorems;;
