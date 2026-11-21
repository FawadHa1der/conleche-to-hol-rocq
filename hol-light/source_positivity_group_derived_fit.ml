(* The occurrence-specific checked telescope preserves complete stored
   constructor fits, including the identical return-index vector. *)
open Con_leche;;
open Source_stored_group_fit_transfer;;
open Source_positivity_telescope_fit;;
open Source_type_context;;
let SOURCE_LFP_GROUP_DERIVED_FIT = prove
 (`!S D cv cval env us ds grp hi rho X m j fs nf crest phi xs idx r ctx prog ks nds body ts.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(hi+LENGTH grp)crest /\
   source_posDeriv r env ctx(SourcePosTele prog(hi+LENGTH grp)nf 0 crest ks nds body)ts /\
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
    source_spineFit S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(source_readFields(hi+LENGTH grp)nds)xs /\
    source_indexValue S cval env phi(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)(source_consValues xs(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho))(MAP(source_readAt(hi+LENGTH grp+nf))(getAppArgs body))=idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`rho:num->V`;`X:num->V`;`m:num`;`j:num`;
    `fs:kexpr list`;`nf:num`;`crest:kexpr`;`phi:kname->num`;`xs:V list`;`idx:V`]SOURCE_LFP_GROUP_CTOR_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi+LENGTH(grp:(kname#kexpr)list)`;
    `nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
    `ts:source_pos_tree list`;`source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho`;`xs:V list`]SOURCE_POS_TELE_SPINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `hi+LENGTH(grp:(kname#kexpr)list)`;`nf:num`;`crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;
    `body:kexpr`;`ts:source_pos_tree list`]SOURCE_POS_TELE_RESULTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];
    DISCH_TAC THEN ASM_REWRITE_TAC[ADD_ASSOC]]);;
let source_positivity_group_derived_fit_theorems=["SOURCE_LFP_GROUP_DERIVED_FIT",SOURCE_LFP_GROUP_DERIVED_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP DERIVED FIT VERIFIED] %s\n%!" name)source_positivity_group_derived_fit_theorems;;
