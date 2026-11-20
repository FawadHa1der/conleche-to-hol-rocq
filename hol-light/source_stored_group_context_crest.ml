(* The actual checked fresh constructor crest is typed in the original
   field context extended by the installed carrier's ordered member holes. *)
open Con_leche;;
open Source_stored_group_semantic_context;;
open Source_crest_context_preservation;;
open Source_crest_image_frames;;
open Source_container_hole_frames;;
let SOURCE_LFP_GROUP_CONTEXT_CREST = prove
 (`!S D env cval ctx hi us ds n m ni ty names grp rest Gamma phi rho X r cty crest ctyty u.
   SetTheory S /\ source_callsSound S cval env phi r /\ GradedEnvModel S env cval /\ source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   GradedDenoted S cval env(mkAppN(EConst n us)(APPEND(MAP(source_readAt hi)ds)rest))phi rho /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND(MAP(source_readAt hi)ds)rest))phi rho=st_pt S) /\
   LENGTH Gamma=hi /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi hi Gamma rho)ds /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cty=SOME crest /\
   source_call_infer r env(hi+LENGTH grp)crest=INR ctyty /\
   source_ensureSort r env(hi+LENGTH grp)ctyty=INR u ==>
   source_framedTypeAt S cval env phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)(hi+LENGTH grp)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`;
    `hi:num`;`us:klevel list`;`ds:kexpr list`;`n:kname`;`m:num`;`ni:num`;`ty:kexpr`;`names:kname list`;
    `grp:(kname#kexpr)list`;`rest:kexpr list`;`Gamma:kexpr list`;`phi:kname->num`;`rho:num->V`;`X:num->V`]
    SOURCE_LFP_GROUP_SEMANTIC_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CREST_CHECKED_CONTEXT_TYPE THEN MAP_EVERY EXISTS_TAC
   [`r:source_calls`;`APPEND(REVERSE(source_readFields hi(MAP SND(grp:(kname#kexpr)list))))Gamma`;
    `MAP FST(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`cty:kexpr`;`ctyty:kexpr`;`u:klevel`] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_REVERSE;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_MAP_IDX_LENGTH;LE_0;ADD_SYM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CREST_FRAMED_IMAGES THEN MAP_EVERY EXISTS_TAC
     [`MAP FST(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;
      `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_MAP_IDX_LENGTH;LE_0] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_IOTA_GOOD];
    ASM_MESON_TAC[ALL_MEM]]);;
let source_stored_group_context_crest_theorems=["SOURCE_LFP_GROUP_CONTEXT_CREST",SOURCE_LFP_GROUP_CONTEXT_CREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP CONTEXT CREST VERIFIED] %s\n%!" name)source_stored_group_context_crest_theorems;;
