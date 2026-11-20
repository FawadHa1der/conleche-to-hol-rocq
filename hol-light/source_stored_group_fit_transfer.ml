(* Full raw constructor fitting agrees with the actual stored LFP row,
   including return indices. Field count is derived from the stored domain. *)
open Con_leche;;
open Source_stored_group_field_transfer;;
open Source_stored_group_result_transfer;;
open Source_stored_ctor_field_length;;
let SOURCE_LFP_GROUP_CTOR_FIT = prove
 (`!S D cv cval env us ds grp hi rho X m j fs nf crest phi xs idx.
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorResult D m j cv nf /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpNames D) /\ source_nameNodup(source_lfpLparams D) /\
   LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(\e. source_fvarRange e<=hi /\ source_bvarBound e=0)ds /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   (source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X m idx j xs <=>
    source_spineFit S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(source_readCtorFields(hi+LENGTH grp)nf crest)xs /\
    source_indexValue S cval env phi(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)(source_consValues xs(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho))(source_readCtorResults(hi+LENGTH grp)nf crest)=idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=nf` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
      `Level_substFn phi(source_lfpLparams D)us`;`source_groupKeyFrame S cval env phi hi ds rho`;`X:num->V`;`fs:kexpr list`]SOURCE_LFP_CTOR_FIELDS_LENGTH) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`rho:num->V`;`X:num->V`;`m:num`;`j:num`;
    `fs:kexpr list`;`nf:num`;`crest:kexpr`;`phi:kname->num`;`xs:V list`]SOURCE_LFP_GROUP_CTOR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X m idx j xs <=> source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X)fs xs /\ source_indexValue S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)(source_consValues xs(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X))(source_getDefault(source_lfpResults D m)j[])=idx` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT] THEN
    ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  ASM_CASES_TAC `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X)fs xs` THENL
   [ALL_TAC;ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`rho:num->V`;`X:num->V`;`m:num`;`j:num`;
    `nf:num`;`crest:kexpr`;`phi:kname->num`;`xs:V list`]SOURCE_LFP_GROUP_CTOR_RESULTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `source_indexValue S cval env phi(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)(source_consValues xs(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho))(source_readCtorResults(hi+LENGTH grp)nf crest)=source_indexValue S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)(source_consValues xs(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X))(source_getDefault(source_lfpResults D m)j[])` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_INDEX_VALUE] THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;
let source_stored_group_fit_transfer_theorems=["SOURCE_LFP_GROUP_CTOR_FIT",SOURCE_LFP_GROUP_CTOR_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP FIT TRANSFER VERIFIED] %s\n%!" name)source_stored_group_fit_transfer_theorems;;
