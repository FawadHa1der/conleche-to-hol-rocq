(* Actual nested group inference constructs the annotated candidate
   context and hence the raw constructor crest's framed type. *)
open Con_leche;;
open Source_container_type_bindings;;
open Source_group_crest_bindings;;
open Source_stored_group_context;;
open Source_fitted_group_context;;
open Source_variable_type_context;;
open Source_type_context;;
open Source_container_hole_frames;;
let SOURCE_LFP_FITTED_GROUP_VARIABLE_CREST = prove
 (`!S D env cval ctx r vars us ds n m ni ty names grp phi rho X cty crest ctyty u.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\ source_boundVariables vars /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)ds /\
   source_nestInstType ctx(LENGTH vars)(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx(LENGTH vars)us ds names[(n,ty)]=INR grp /\
   ALL(\a. GradedDenoted S cval env(source_readAt(LENGTH vars)a)phi rho)ds /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    rho(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt(LENGTH vars)a)phi rho)ds) /\
   GSat S cval env(source_variableContext vars)phi rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi(LENGTH vars)ds rho))X /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp)cty=SOME crest /\
   source_call_infer r env(LENGTH vars+LENGTH grp)crest=INR ctyty /\
   source_ensureSort r env(LENGTH vars+LENGTH grp)ctyty=INR u ==>
   source_variableTypeAt S cval env phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi(LENGTH vars)ds rho)X grp)rho)(APPEND vars(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp))crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame(LENGTH(vars:kexpr list)))ds` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(LENGTH(vars:kexpr list))ty /\ source_knownVariables vars ty` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`LENGTH(vars:kexpr list)`;`SourceNestKey n us ds`;
     `ni:num`;`ty:kexpr`;`vars:kexpr list`]SOURCE_NEST_INST_TYPE_BINDINGS) THEN
    ASM_REWRITE_TAC[SOURCE_KEYARGS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\p:kname#kexpr. source_frame(LENGTH(vars:kexpr list))(SND p) /\ source_knownVariables vars(SND p))grp`
    ASSUME_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`ctx:source_nest_ctx`;`env:kenv`;`LENGTH(vars:kexpr list)`;`us:klevel list`;`ds:kexpr list`;
      `[(n:kname,ty:kexpr)]`;`grp:(kname#kexpr)list`;`vars:kexpr list`]SOURCE_NEST_GROW_GROUP_BINDINGS) THEN
    ASM_REWRITE_TAC[ALL;SND];ALL_TAC] THEN
  SUBGOAL_THEN `GSat S cval env(source_variableContext(APPEND vars(source_mapIdx(\i p:kname#kexpr.
     EFVar(LENGTH(vars:kexpr list)+i)(SND p))grp)))phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi(LENGTH vars)ds rho)X grp)rho)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`;
     `LENGTH(vars:kexpr list)`;`us:klevel list`;`ds:kexpr list`;`n:kname`;`m:num`;`ni:num`;`ty:kexpr`;
     `names:kname list`;`grp:(kname#kexpr)list`;`vars:kexpr list`;`phi:kname->num`;`rho:num->V`;`X:num->V`]
      SOURCE_LFP_FITTED_GROUP_CONTEXT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi(LENGTH(vars:kexpr list))ds rho)X grp)rho)(LENGTH vars+LENGTH grp)crest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GROUP_CHECKED_CREST_TYPE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ds:kexpr list`;`us:klevel list`;`cty:kexpr`;`ctyty:kexpr`;`u:klevel`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_VARIABLE_TYPE_AT;LENGTH_APPEND;SOURCE_MAP_IDX_LENGTH] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ENUMERATED_GROUP_HOLES_BOUND THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`vars:kexpr list`;`grp:(kname#kexpr)list`;`ds:kexpr list`;`us:klevel list`;`cty:kexpr`;`crest:kexpr`]
      SOURCE_GROUP_CREST_BINDINGS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];
    ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE]]);;
let source_fitted_group_variable_crest_theorems=[
 "SOURCE_LFP_FITTED_GROUP_VARIABLE_CREST",SOURCE_LFP_FITTED_GROUP_VARIABLE_CREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED GROUP VARIABLE CREST VERIFIED] %s\n%!" name)source_fitted_group_variable_crest_theorems;;
