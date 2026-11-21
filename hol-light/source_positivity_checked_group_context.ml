(* The actual mutual-group instantiation checks provide every index
   telescope equality needed to extend a directed positivity relation. *)
open Con_leche;;
open Source_recorded_group_index_domains;;
open Source_positivity_group_monotone_context;;
open Source_positivity_monotone_context;;
open Source_stored_group_monotone_relation;;
open Source_positivity_tree;;
let SOURCE_POS_CHECKED_GROUP_CONTEXT = prove
 (`!S D env cval phi ctx prog hi n us ds ni ty names grp rel.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   hi=source_hiAt ctx(LENGTH prog) /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_posMonoContext S ctx prog hi rel ==>
   source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds grp))=hi+LENGTH grp /\
   source_posMonoContext S ctx(source_posGroupStack ctx prog us ds grp)(hi+LENGTH grp)
    (source_lfpGroupMonoRel S D(Level_substFn phi(source_lfpLparams D)us)grp
     (source_groupKeyFrame S cval env phi hi ds)rel) /\
   (!rho rho'. rel rho rho' ==> !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
     (source_groupKeyFrame S cval env phi hi ds rho)(source_groupKeyFrame S cval env phi hi ds rho')
     (source_lfpIndices D m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!rho rho'. rel rho rho' ==> !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
     (source_groupKeyFrame S cval env phi hi ds rho)(source_groupKeyFrame S cval env phi hi ds rho')
     (source_lfpIndices D m)` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`D:source_lfp_datum`;`ctx:source_nest_ctx`;
     `hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`;`names:kname list`;
     `grp:(kname#kexpr)list`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]SOURCE_LFP_RECORDED_GROUP_INDEX_DOMAINS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[SOURCE_POS_MONO_CONTEXT;SOURCE_AGREES_OFF];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK;LENGTH_APPEND;LENGTH_REVERSE;LENGTH_MAP;SOURCE_HI_AT] THEN
    REWRITE_TAC[ADD_ASSOC] THEN MESON_TAC[ADD_ASSOC;ADD_SYM];
    SUBGOAL_THEN `source_ctxNumParams ctx<=hi` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_HI_AT;GSYM ADD_ASSOC;LE_ADD];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_POS_GROUP_MONO_CONTEXT THEN EXISTS_TAC `env:kenv` THEN EXISTS_TAC `cval:kname->(kname->num)->V` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_positivity_checked_group_context_theorems=["SOURCE_POS_CHECKED_GROUP_CONTEXT",SOURCE_POS_CHECKED_GROUP_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CHECKED GROUP CONTEXT VERIFIED] %s\n%!" name)source_positivity_checked_group_context_theorems;;

