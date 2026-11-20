(* The actual common-parameter fit constructs the group context even
   when the caller's index arguments still live below local field binders. *)
open Con_leche;;
open Source_stored_group_context;;
open Source_stored_group_annotations;;
open Source_hole_satisfaction;;
let SOURCE_LFP_FITTED_GROUP_CONTEXT = prove
 (`!S D env cval ctx hi us ds n m ni ty names grp vars phi rho X.
   SetTheory S /\ GradedEnvModel S env cval /\ source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   ALL(\a. GradedDenoted S cval env(source_readAt hi a)phi rho)ds /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    rho(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt hi a)phi rho)ds) /\
   LENGTH vars=hi /\ GSat S cval env(source_variableContext vars)phi rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X ==>
   GSat S cval env(source_variableContext(APPEND vars(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)))phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_HOLE_CONTEXT_GSAT THEN ASM_REWRITE_TAC[SOURCE_GROUP_HOLE_TYPES] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`n:kname`;`ni:num`;`ty:kexpr`;
    `names:kname list`;`grp:(kname#kexpr)list`;`phi:kname->num`;`rho:num->V`;`X:num->V`]
    SOURCE_LFP_GROUP_ANNOTATIONS) THEN ASM_REWRITE_TAC[]);;
let source_fitted_group_context_theorems=["SOURCE_LFP_FITTED_GROUP_CONTEXT",SOURCE_LFP_FITTED_GROUP_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED GROUP CONTEXT VERIFIED] %s\n%!" name)source_fitted_group_context_theorems;;
