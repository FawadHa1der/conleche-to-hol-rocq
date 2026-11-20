(* Actual constructor row support with prior-name provenance retained
   in every recursive field callback. *)
open Con_leche;;
open Source_stored_checked_variable_support;;
open Source_nested_key_crest;;
open Source_retained_key_satisfaction;;
open Source_container_type_frames;;
open Source_container_hole_frames;;
open Source_nested_variable_types;;
open Source_nested_telescope_context;;
open Source_stored_ctor_syntax;;
open Source_stored_resolved_row;;
open Source_resolution_syntax;;
let SOURCE_LFP_RESOLVED_FRESH_SUPPORT = prove
 (`!S D cv cval env us ds grp hi m j fs nf crest phi r ctx fuel prog st ks nds body st' k q rel outer P n seed ni ty names indices kb rel0 ctyty u prior.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_resolutionCalls prior env r /\ source_constsResolve prior crest /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxNumParams ctx<=hi /\
   source_nestFields(source_nestPos r env ctx fuel)prog(hi+LENGTH(grp:(kname#kexpr)list))nf 0 crest st=INR(ks,(nds,(body,st'))) /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorResult D m j cv nf /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpNames D) /\ source_nameNodup(source_lfpLparams D) /\
   LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\
   ALL(source_frame hi)ds /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_hiAt ctx(LENGTH(prog:source_nest_hole list))=hi+LENGTH(grp:(kname#kexpr)list) /\ source_ctxNumParams ctx+k=hi+LENGTH(grp:(kname#kexpr)list) /\ LENGTH(grp:(kname#kexpr)list)<=k /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))a)(getAppArgs body) /\
   (!i. i<nf /\ ~source_kindOrdinary(source_getDefault ks i SourceOrdinary) ==>
     ~source_structUsedLater(source_closeTelescope nds(hi+LENGTH(grp:(kname#kexpr)list))body)0 i) /\
   P st /\ source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   hi=source_hiAt ctx(LENGTH(outer:source_nest_hole list)) /\
   prog=APPEND(REVERSE(source_groupNews us ds hi grp))outer /\ q=source_closedOccurrence ctx outer hi /\
   source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))outer hi rel /\
   source_nthOption(source_lfpNames D)seed=SOME n /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_nestedVariableTypes S cval env phi rel0(hi+kb)(mkAppN(EConst n us)(APPEND ds indices)) /\
   rel=source_dropRel kb rel0 /\
   source_call_infer r env(hi+LENGTH grp)crest=INR ctyty /\
   source_ensureSort r env(hi+LENGTH grp)ctyty=INR u /\
   (!d rel' e before out. P before /\ source_constsResolve prior e /\ source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog d 0 e before=INR out ==>
     P(SND(SND out)) /\ source_nestedFieldConclusion S cval env phi ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d(FST(SND out))
      (source_closedOccurrence ctx prog d)rel') /\
   source_lfpFieldBounds S D /\ m<source_lfpWidth D ==>
   P st' /\ ?B. (!rho. source_smallAt S(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(B rho)) /\ source_parameterBound(source_ctxNumParams ctx)hi B /\
    source_lfpRowSupport S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds)grp q(\rho. rel rho rho)rel m j(\rho X. B rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=0 /\
    source_bvarBound(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS;SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame hi ty` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_FRAME THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`SourceNestKey n us ds`;`ni:num`] THEN
    ASM_REWRITE_TAC[SOURCE_KEYARGS] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\p:kname#kexpr. source_frame hi(SND p))grp` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_FRAMES THEN MAP_EVERY EXISTS_TAC
     [`names:kname list`;`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`[(n:kname,ty:kexpr)]`] THEN
    ASM_REWRITE_TAC[ALL;SND] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(hi+LENGTH(grp:(kname#kexpr)list))crest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_FRAME_CREST_FRAMED THEN MAP_EVERY EXISTS_TAC
     [`ds:kexpr list`;`us:klevel list`;`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedVariableTypes S cval env phi(source_lfpGroupRel S D(Level_substFn phi(source_lfpLparams D)us)grp(source_groupKeyFrame S cval env phi hi ds)rel)(hi+LENGTH grp)crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
     `ctx:source_nest_ctx`;`r:source_calls`;`us:klevel list`;`ds:kexpr list`;`n:kname`;`seed:num`;`ni:num`;`ty:kexpr`;
     `names:kname list`;`grp:(kname#kexpr)list`;`indices:kexpr list`;`hi:num`;`kb:num`;`phi:kname->num`;
     `rel0:(num->V)->(num->V)->bool`;`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`;`ctyty:kexpr`;`u:klevel`]
      SOURCE_LFP_NESTED_KEY_CREST) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `!sigma. rel sigma sigma ==> source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds sigma)` ASSUME_TAC THENL
   [X_GEN_TAC `sigma:num->V` THEN ASM_REWRITE_TAC[SOURCE_DROP_REL] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_RETAINED_KEY_SAT THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`seed:num`;`n:kname`;`indices:kexpr list`;`ni:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GEM_LEGACY;SOURCE_NESTED_VARIABLE_TYPED;SOURCE_NESTED_TYPED_ON];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `us:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`m:num`;`j:num`;`fs:kexpr list`;`nf:num`;`crest:kexpr`;
    `phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`k:num`;`q:num->num->bool`;
    `rel:(num->V)->(num->V)->bool`;`outer:source_nest_hole list`;`P:source_nest_state->bool`;`prior:kenv`]SOURCE_LFP_RESOLVED_ROW_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE;ALL_MEM;SOURCE_NESTED_RELATION_FRAME];REWRITE_TAC[]]);;
let source_stored_resolved_fresh_theorems=["SOURCE_LFP_RESOLVED_FRESH_SUPPORT",SOURCE_LFP_RESOLVED_FRESH_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RESOLVED FRESH VERIFIED] %s\n%!" name)source_stored_resolved_fresh_theorems;;
