(* The actual checked return guard upgrades a transferred normalized field
   spine to the entire stored constructor fit at another candidate frame. *)
open Con_leche;;
open Source_positivity_group_derived_fit;;
open Source_positivity_result_agreement;;
let SOURCE_LFP_GROUP_DERIVED_TRANSFER = prove
 (`!S D cv cval env us ds grp hi rho X m j fs nf crest phi xs idx r ctx prog ks nds body ts rho' Y.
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
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_framedTypeAt S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')(hi+LENGTH grp)crest /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho') /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho'))Y /\
   source_hiAt ctx(LENGTH prog)<=hi+LENGTH grp /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs body) /\
   source_agreeOff(source_closedHoles(hi+LENGTH grp)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho') /\
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X m idx j xs /\
   source_spineFit S cval env phi(source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho')(source_readFields(hi+LENGTH grp)nds)xs ==>
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y m idx j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;
    `D:source_lfp_datum`;
    `cv:constant_val`;
    `cval:kname->(kname->num)->V`;
    `env:kenv`;
    `us:klevel list`;
    `ds:kexpr list`;
    `grp:(kname#kexpr)list`;
    `hi:num`;
    `rho:num->V`;
    `X:num->V`;
    `m:num`;
    `j:num`;
    `fs:kexpr list`;
    `nf:num`;
    `crest:kexpr`;
    `phi:kname->num`;
    `xs:V list`;
    `idx:V`;
    `r:source_calls`;
    `ctx:source_nest_ctx`;
    `prog:source_nest_hole list`;
    `ks:source_nest_kind list`;
    `nds:kexpr list`;
    `body:kexpr`;
    `ts:source_pos_tree list`]SOURCE_LFP_GROUP_DERIVED_FIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;
    `D:source_lfp_datum`;
    `cv:constant_val`;
    `cval:kname->(kname->num)->V`;
    `env:kenv`;
    `us:klevel list`;
    `ds:kexpr list`;
    `grp:(kname#kexpr)list`;
    `hi:num`;
    `rho':num->V`;
    `Y:num->V`;
    `m:num`;
    `j:num`;
    `fs:kexpr list`;
    `nf:num`;
    `crest:kexpr`;
    `phi:kname->num`;
    `xs:V list`;
    `idx:V`;
    `r:source_calls`;
    `ctx:source_nest_ctx`;
    `prog:source_nest_hole list`;
    `ks:source_nest_kind list`;
    `nds:kexpr list`;
    `body:kexpr`;
    `ts:source_pos_tree list`]SOURCE_LFP_GROUP_DERIVED_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`r:source_calls`;`env:kenv`;
    `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi+LENGTH(grp:(kname#kexpr)list)`;`nf:num`;`0`;
    `crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`;
    `source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho`;
    `source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho')Y grp)rho'`;
    `xs:V list`;`source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m`]SOURCE_POS_TELE_RESULT_INDEX_AGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;ADD_ASSOC] THEN MESON_TAC[]]);;
let source_positivity_fit_preservation_theorems=["SOURCE_LFP_GROUP_DERIVED_TRANSFER",SOURCE_LFP_GROUP_DERIVED_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FIT PRESERVATION VERIFIED] %s\n%!" name)source_positivity_fit_preservation_theorems;;
