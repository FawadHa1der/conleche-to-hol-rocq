(* The common parameter source context types a checked constructor crest
   for every candidate, independently of the member used at a cache hit. *)
open Con_leche;;
open Source_parameter_key_context;;
open Source_fitted_group_variable_crest;;
open Source_stored_group_relation;;
open Source_nested_variable_types;;
open Source_container_hole_frames;;
let SOURCE_LFP_KEY_CONTEXT_SAT = prove
 (`!S D env cval phi us ds hi rel rho. source_lfpKeyContext S D env cval phi us ds hi rel /\ rel rho rho ==>
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)`,
  REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT;SOURCE_LFP_KEY_CONTEXT_AT] THEN MESON_TAC[]);;
let SOURCE_LFP_PARAMETER_GROUP_CREST = prove
 (`!S D env cval ctx r us ds n m ni ty names grp hi phi rel cty crest ctyty u.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_lfpKeyContext S D env cval phi us ds hi rel /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cty=SOME crest /\
   source_call_infer r env(hi+LENGTH grp)crest=INR ctyty /\
   source_ensureSort r env(hi+LENGTH grp)ctyty=INR u ==>
   source_nestedVariableTypes S cval env phi
    (source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)
    (hi+LENGTH grp)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpKeyContext S D env cval phi us ds hi rel` THEN REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT] THEN
  DISCH_THEN(X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC) THEN REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN
  EXISTS_TAC `APPEND(vars:kexpr list)(source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[LENGTH_APPEND;SOURCE_MAP_IDX_LENGTH];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_LFP_GROUP_REL] THEN
  DISCH_THEN(X_CHOOSE_THEN `base:num->V`(X_CHOOSE_THEN `base':num->V`
    (X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_lfpKeyContextAt S D env cval phi us ds hi vars base /\
    source_lfpKeyContextAt S D env cval phi us ds hi vars base'` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
      `ctx:source_nest_ctx`;`r:source_calls`;`vars:kexpr list`;`us:klevel list`;`ds:kexpr list`;
      `n:kname`;`m:num`;`ni:num`;`ty:kexpr`;`names:kname list`;`grp:(kname#kexpr)list`;
      `phi:kname->num`;`base:num->V`;`X:num->V`;`cty:kexpr`;`crest:kexpr`;`ctyty:kexpr`;`u:klevel`]
       SOURCE_LFP_FITTED_GROUP_VARIABLE_CREST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_KEY_CONTEXT_AT;ALL_MEM];ASM_REWRITE_TAC[]];
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
      `ctx:source_nest_ctx`;`r:source_calls`;`vars:kexpr list`;`us:klevel list`;`ds:kexpr list`;
      `n:kname`;`m:num`;`ni:num`;`ty:kexpr`;`names:kname list`;`grp:(kname#kexpr)list`;
      `phi:kname->num`;`base':num->V`;`Y:num->V`;`cty:kexpr`;`crest:kexpr`;`ctyty:kexpr`;`u:klevel`]
       SOURCE_LFP_FITTED_GROUP_VARIABLE_CREST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_KEY_CONTEXT_AT;ALL_MEM];ASM_REWRITE_TAC[]]]);;
let source_parameter_group_crest_theorems=[
 "SOURCE_LFP_KEY_CONTEXT_SAT",SOURCE_LFP_KEY_CONTEXT_SAT;
 "SOURCE_LFP_PARAMETER_GROUP_CREST",SOURCE_LFP_PARAMETER_GROUP_CREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PARAMETER GROUP CREST VERIFIED] %s\n%!" name)source_parameter_group_crest_theorems;;
