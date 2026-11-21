(* A direct frame derivation may be reused at any checked retained source
   context. Its common annotated variables, rather than a chosen forest
   occurrence, construct both ordered candidate constructor contexts. *)
open Con_leche;;
open Source_fitted_group_variable_crest;;
open Source_parameter_key_context;;
open Source_stored_group_monotone_relation;;
open Source_nested_variable_types;;
open Source_container_hole_frames;;
let SOURCE_LFP_KEY_CONTEXT_CREST = prove
 (`!S D env cval ctx r vars hi us ds n m ni ty names grp phi rho X cty crest ctyty u.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\ LENGTH vars=hi /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_lfpKeyContextAt S D env cval phi us ds hi vars rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho))X /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cty=SOME crest /\
   source_call_infer r env(hi+LENGTH grp)crest=INR ctyty /\
   source_ensureSort r env(hi+LENGTH grp)ctyty=INR u ==>
   source_variableTypeAt S cval env phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)
    (APPEND vars(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp))crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpKeyContextAt S D env cval phi us ds hi vars rho` THEN
  REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `ctx:source_nest_ctx`;`r:source_calls`;`vars:kexpr list`;`us:klevel list`;`ds:kexpr list`;
   `n:kname`;`m:num`;`ni:num`;`ty:kexpr`;`names:kname list`;`grp:(kname#kexpr)list`;
   `phi:kname->num`;`rho:num->V`;`X:num->V`;`cty:kexpr`;`crest:kexpr`;`ctyty:kexpr`;`u:klevel`]
    SOURCE_LFP_FITTED_GROUP_VARIABLE_CREST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_POS_KEY_ORDERED_CREST_CONTEXT = prove
 (`!S D env cval ctx r hi us ds n m ni ty names grp phi rel cty crest ctyty u.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_lfpKeyContext S D env cval phi us ds hi rel /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cty=SOME crest /\
   source_call_infer r env(hi+LENGTH grp)crest=INR ctyty /\
   source_ensureSort r env(hi+LENGTH grp)ctyty=INR u ==>
   source_nestedVariableTypes S cval env phi
    (source_lfpGroupMonoRel S D(Level_substFn phi(source_lfpLparams D)us)
     grp(source_groupKeyFrame S cval env phi hi ds)rel)(hi+LENGTH grp)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpKeyContext S D env cval phi us ds hi rel` THEN
  REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT] THEN DISCH_THEN(X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN
  EXISTS_TAC `APPEND vars(source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;SOURCE_MAP_IDX_LENGTH] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_LFP_GROUP_MONO_REL] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V`
   (X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SOURCE_LFP_KEY_CONTEXT_CREST THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`n:kname`;`m:num`;`ni:num`;`ty:kexpr`;`names:kname list`;
   `cty:kexpr`;`ctyty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_positivity_key_crest_context_theorems=[
 "SOURCE_LFP_KEY_CONTEXT_CREST",SOURCE_LFP_KEY_CONTEXT_CREST;
 "SOURCE_POS_KEY_ORDERED_CREST_CONTEXT",SOURCE_POS_KEY_ORDERED_CREST_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY KEY CREST CONTEXT VERIFIED] %s\n%!" name)source_positivity_key_crest_context_theorems;;
