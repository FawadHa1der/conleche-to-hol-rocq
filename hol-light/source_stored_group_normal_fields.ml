(* Exact stored field fitting for the normalized fields returned by the
   accepted nested constructor walk, at arbitrary typed group candidates. *)
open Con_leche;;
open Source_normal_crest_fields;;
open Source_stored_group_field_transfer;;
let SOURCE_LFP_GROUP_NORMAL_FIELDS = prove
 (`!S D cv cval env us ds grp hi rho X m j fs nf crest phi xs r ctx fuel prog st ks nds body st'.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(hi+LENGTH grp)crest /\
   source_nestFields(source_nestPos r env ctx fuel)prog(hi+LENGTH grp)nf 0 crest st=INR(ks,(nds,(body,st'))) /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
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
   (source_spineFit S cval env phi
     (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)
     (source_readFields(hi+LENGTH grp)nds)xs <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (Level_substFn phi(source_lfpLparams D)us)
     (source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X)fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`rho:num->V`;`X:num->V`;`m:num`;`j:num`;
    `fs:kexpr list`;`nf:num`;`crest:kexpr`;`phi:kname->num`;`xs:V list`]SOURCE_LFP_GROUP_CTOR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`hi+LENGTH(grp:(kname#kexpr)list)`;
    `nf:num`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
    `st':source_nest_state`;`source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho`;`xs:V list`]SOURCE_NORMAL_CREST_SPINE) THEN
  ASM_REWRITE_TAC[]);;
let source_stored_group_normal_fields_theorems=[
 "SOURCE_LFP_GROUP_NORMAL_FIELDS",SOURCE_LFP_GROUP_NORMAL_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP NORMAL FIELDS VERIFIED] %s\n%!" name)source_stored_group_normal_fields_theorems;;
