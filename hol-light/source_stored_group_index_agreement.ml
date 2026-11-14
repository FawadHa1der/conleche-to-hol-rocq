(* N2 applies to every stored component of an actual grown group, including
   components other than the triggering head. *)
open Con_leche;;
open Source_stored_group_index_members;;
open Source_stored_index_agreement;;
let SOURCE_LFP_GROUP_INDEX_DOMAINS = prove
 (`!S env cval blocks D ctx hi n us ds ni ty names grp phi rho rho'.
   source_lfpSupportedState S env cval blocks /\ MEM D blocks /\ source_lfpTableShape D /\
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
   [ASM_MESON_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_READING_STATE;SOURCE_LFP_FORMER_STATE;
     SOURCE_LFP_FORMER_RECORDS;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `m<source_lfpMembers D` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;
   `ds:kexpr list`;`ni:num`;`ty:kexpr`;`names:kname list`;`grp:(kname#kexpr)list`]SOURCE_LFP_GROUP_INSTANCES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `p:kname#kexpr`(X_CHOOSE_THEN `cv:constant_val`
    (X_CHOOSE_THEN `caps:ind_caps`(X_CHOOSE_THEN `nj:num` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
   `D:source_lfp_datum`;`m:num`;`FST(p:kname#kexpr)`;`cv:constant_val`;`caps:ind_caps`;`ctx:source_nest_ctx`;
   `hi:num`;`us:klevel list`;`ds:kexpr list`;`nj:num`;`SND(p:kname#kexpr)`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]
    SOURCE_LFP_COVERED_INDEX_AGREEMENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];MESON_TAC[]]);;
let SOURCE_LFP_INDEX_SPACE_AGREEMENT = prove
 (`!S D phi rho rho'.
   (!m. m<source_lfpWidth D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho rho'(source_lfpIndices D m)) ==>
   !m. m<source_lfpWidth D ==> source_lfpIndexSpace S D phi rho m=source_lfpIndexSpace S D phi rho' m`,
  REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN MESON_TAC[SOURCE_TELE_EQ_TOWER]);;
let source_stored_group_index_agreement_theorems=[
 "SOURCE_LFP_GROUP_INDEX_DOMAINS",SOURCE_LFP_GROUP_INDEX_DOMAINS;
 "SOURCE_LFP_INDEX_SPACE_AGREEMENT",SOURCE_LFP_INDEX_SPACE_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP INDEX AGREEMENT VERIFIED] %s\n%!" name)source_stored_group_index_agreement_theorems;;
