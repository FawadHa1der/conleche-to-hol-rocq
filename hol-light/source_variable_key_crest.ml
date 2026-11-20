(* An actual typed named field and executed parameter scope guard provide
   the source context and fitted values for the fresh group constructor. *)
open Con_leche;;
open Source_variable_key_context;;
open Source_retained_key_fit;;
open Source_fitted_group_variable_crest;;
open Source_variable_type_context;;
let SOURCE_LFP_VARIABLE_KEY_CREST = prove
 (`!S D env cval ctx r vars us ds n m ni ty names grp indices hi k phi rho X cty crest ctyty u.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   ALL(source_frame hi)ds /\
   source_nestInstType ctx(hi)(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx(hi)us ds names[(n,ty)]=INR grp /\
   LENGTH vars=hi+k /\
   source_variableTypeAt S cval env phi rho vars(mkAppN(EConst n us)(APPEND ds indices)) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi(hi)ds(source_dropFrame k rho)))X /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cty=SOME crest /\
   source_call_infer r env(hi+LENGTH grp)crest=INR ctyty /\
   source_ensureSort r env(hi+LENGTH grp)ctyty=INR u ==>
   source_variableTypeAt S cval env phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi(hi)ds(source_dropFrame k rho))X grp)(source_dropFrame k rho))(APPEND(source_take hi vars)(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp))crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
   `vars:kexpr list`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`hi:num`;`k:num`]
    SOURCE_VARIABLE_KEY_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_lfpLparams D)us)(source_dropFrame k rho)(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt hi a)phi(source_dropFrame k rho))ds)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_RETAINED_KEY_FIT THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`m:num`;`n:kname`;`indices:kexpr list`;`ni:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GEM_LEGACY;SOURCE_VARIABLE_TYPE_FRAMED];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `ctx:source_nest_ctx`;`r:source_calls`;`source_take hi(vars:kexpr list)`;`us:klevel list`;`ds:kexpr list`;
    `n:kname`;`m:num`;`ni:num`;`ty:kexpr`;`names:kname list`;`grp:(kname#kexpr)list`;
    `phi:kname->num`;`source_dropFrame k rho`;`X:num->V`;`cty:kexpr`;`crest:kexpr`;`ctyty:kexpr`;`u:klevel`]
     SOURCE_LFP_FITTED_GROUP_VARIABLE_CREST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[ALL_MEM]);;
let source_variable_key_crest_theorems=["SOURCE_LFP_VARIABLE_KEY_CREST",SOURCE_LFP_VARIABLE_KEY_CREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE VARIABLE KEY CREST VERIFIED] %s\n%!" name)source_variable_key_crest_theorems;;
