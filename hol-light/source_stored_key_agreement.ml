(* The enclosing relation descends through retained local binders. Each
   executed member N2 check then supplies the actual stored index agreement. *)
open Con_leche;;
open Source_recursive_frame_shift;;
open Source_stored_group_index_agreement;;
let SOURCE_CLOSED_HOLES_ADD_AT = prove
 (`!d lo hi k i. source_closedHoles(d+k)lo hi(i+k) <=> source_closedHoles d lo hi i`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `i<d` THEN ASM_REWRITE_TAC[SOURCE_CLOSED_HOLES;LT_ADD_RCANCEL] THEN
  SUBGOAL_THEN `(d+k)-1-(i+k)=d-1-i` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_SUB_ASSOC] THEN ASM_SIMP_TAC[SOURCE_OFFSET_ADD;ADD_SUB];REWRITE_TAC[]]);;
let SOURCE_DROP_REL_AGREES_OFF = prove
 (`!rel d lo hi k. source_agreesOff rel(source_closedHoles(d+k)lo hi) ==>
   source_agreesOff(source_dropRel k rel)(source_closedHoles d lo hi)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_AGREES_OFF;SOURCE_DROP_REL] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_AGREE_OFF;SOURCE_DROP_FRAME] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_agreeOff(source_closedHoles(d+k)lo hi)(rho:num->V)rho'` MP_TAC THENL
   [ASM_MESON_TAC[];REWRITE_TAC[SOURCE_AGREE_OFF] THEN DISCH_THEN(MP_TAC o SPEC `i+k`) THEN
    ASM_REWRITE_TAC[SOURCE_CLOSED_HOLES_ADD_AT]]);;
let SOURCE_LFP_GROUP_DROPPED_INDEX_AGREEMENT = prove
 (`!S env cval blocks D ctx hi k n us ds ni ty names grp phi rel.
   source_lfpSupportedState S env cval blocks /\ MEM D blocks /\ source_lfpTableShape D /\
   (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_agreesOff rel(source_closedHoles(hi+k)(source_ctxNumParams ctx)hi) ==>
   !sigma sigma' m. source_dropRel k rel sigma sigma' /\ m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
     (source_groupKeyFrame S cval env phi hi ds sigma)(source_groupKeyFrame S cval env phi hi ds sigma')(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_agreesOff(source_dropRel k rel)(source_closedHoles hi(source_ctxNumParams ctx)hi)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DROP_REL_AGREES_OFF THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`;`m:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
   `D:source_lfp_datum`;`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`;
   `names:kname list`;`grp:(kname#kexpr)list`;`phi:kname->num`;`sigma:num->V`;`sigma':num->V`]SOURCE_LFP_GROUP_INDEX_DOMAINS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_AGREES_OFF];DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[]]);;
let source_stored_key_agreement_theorems=[
 "SOURCE_CLOSED_HOLES_ADD_AT",SOURCE_CLOSED_HOLES_ADD_AT;
 "SOURCE_DROP_REL_AGREES_OFF",SOURCE_DROP_REL_AGREES_OFF;
 "SOURCE_LFP_GROUP_DROPPED_INDEX_AGREEMENT",SOURCE_LFP_GROUP_DROPPED_INDEX_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED KEY AGREEMENT VERIFIED] %s\n%!" name)source_stored_key_agreement_theorems;;
