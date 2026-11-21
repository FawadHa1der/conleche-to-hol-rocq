(* Executed N2 is local to the retained former record. Constructor-model
   installation for the current block is not required at this stage. *)
open Con_leche;;
open Source_stored_group_index_members;;
open Source_stored_index_agreement;;
let SOURCE_LFP_RECORDED_GROUP_INDEX_DOMAINS = prove
 (`!S env cval D ctx hi n us ds ni ty names grp phi rho rho'.
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)rho rho' ==>
   !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
     (source_groupKeyFrame S cval env phi hi ds rho)
     (source_groupKeyFrame S cval env phi hi ds rho')(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerSyntax D env /\ source_lfpWidth D=source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `m<source_lfpMembers D` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;
   `ds:kexpr list`;`ni:num`;`ty:kexpr`;`names:kname list`;`grp:(kname#kexpr)list`]SOURCE_LFP_GROUP_INSTANCES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `p:kname#kexpr`(X_CHOOSE_THEN `cv:constant_val`
    (X_CHOOSE_THEN `caps:ind_caps`(X_CHOOSE_THEN `nj:num` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_LEVEL_PARAMS_LOOKUP;SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`m:num`;`FST(p:kname#kexpr)`;`cv:constant_val`;`caps:ind_caps`;
   `ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`nj:num`;`SND(p:kname#kexpr)`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]SOURCE_LFP_INDEX_AGREEMENT) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_recorded_group_index_domains_theorems=[
 "SOURCE_LFP_RECORDED_GROUP_INDEX_DOMAINS",SOURCE_LFP_RECORDED_GROUP_INDEX_DOMAINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED GROUP INDEX DOMAINS VERIFIED] %s\n%!" name)source_recorded_group_index_domains_theorems;;
