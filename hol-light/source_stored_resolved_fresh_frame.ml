(* Actual group traversal with prior-supported field callbacks and
   only the selected existing stored core. *)
open Con_leche;;
open Source_stored_fresh_group_support;;
open Source_stored_group_occurrences;;
open Source_nest_frames;;
open Source_stored_resolved_fresh_group;;
open Source_stored_local_key_finite;;
open Source_stored_local_indices;;
open Source_nested_prior_syntax;;
let SOURCE_LFP_RESOLVED_FRESH_FRAME = prove
 (`!S D cval env us ds grp hi phi r ctx fuel prog st st' q rel outer K n seed ni ty names indices kb rel0 prior.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_storedResolved prior env /\ source_resolutionCalls prior env r /\ ALL(source_constsResolve prior)ds /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxNumParams ctx<=hi /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\ source_lfpTableShape D /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c(MAP FST grp) <=> MEM c(source_lfpNames D)) /\ ALL(source_frame hi)ds /\
   source_keysAll K st /\ source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   hi=source_hiAt ctx(LENGTH(outer:source_nest_hole list)) /\
   prog=APPEND(REVERSE(source_groupNews us ds hi grp))outer /\ q=source_closedOccurrence ctx outer hi /\
   source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))outer hi rel /\
   source_nthOption(source_lfpNames D)seed=SOME n /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_nestedVariableTypes S cval env phi rel0(hi+kb)(mkAppN(EConst n us)(APPEND ds indices)) /\
   rel=source_dropRel kb rel0 /\
   (!d rel' e before out. source_keysAll K before /\ source_constsResolve prior e /\
     source_nestedRelationFrame S ctx(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog d 0 e before=INR out ==>
     source_keysAll K(SND(SND out)) /\ source_nestedFieldConclusion S cval env phi ctx
      (source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))prog d(FST(SND out))
      (source_closedOccurrence ctx prog d)rel') /\ source_lfpFieldBounds S D /\
   source_nestFrame ctx r env(source_nestPos r env ctx fuel)outer hi us ds(LENGTH ds)grp st=INR st' ==>
   source_keysAll K st' /\
   (!m j fs. m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
    ?B. (!rho. source_smallAt S(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(B rho)) /\
     source_parameterBound(source_ctxNumParams ctx)hi B /\
     source_lfpRowSupport S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds)
      grp q(\rho. rel rho rho)rel m j(\rho X. B rho))`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))=hi+LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND;LENGTH_REVERSE;SOURCE_GROUP_NEWS_LENGTH] THEN REWRITE_TAC[ADD_AC];ALL_TAC] THEN
  UNDISCH_TAC `source_nestFrame ctx r env(source_nestPos r env ctx fuel)outer hi us ds(LENGTH ds)grp st=INR st'` THEN
  REWRITE_TAC[SOURCE_NEST_FRAME;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `unused:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cs:(constant_val#num)list`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `out:(source_nest_kind list#kexpr)list#source_nest_state` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `SND(out:(source_nest_kind list#kexpr)list#source_nest_state)=st'` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "sum"];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestCtors ctx r env(\crest. source_nestPos r env ctx fuel)prog(hi+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cs st=INR(FST(out:(source_nest_kind list#kexpr)list#source_nest_state),st')` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GROUP_NEWS] THEN ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`us:klevel list`;
    `ds:kexpr list`;`grp:(kname#kexpr)list`;`hi:num`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;
    `prog:source_nest_hole list`;`st:source_nest_state`;`FST(out:(source_nest_kind list#kexpr)list#source_nest_state)`;
    `st':source_nest_state`;`LENGTH(source_ctxNames ctx)+LENGTH(outer:source_nest_hole list)+LENGTH(grp:(kname#kexpr)list)`;`q:num->num->bool`;
    `rel:(num->V)->(num->V)->bool`;`outer:source_nest_hole list`;`K:source_nest_key->bool`;`n:kname`;`seed:num`;
    `ni:num`;`ty:kexpr`;`names:kname list`;`indices:kexpr list`;`kb:num`;`rel0:(num->V)->(num->V)->bool`;
    `cs:(constant_val#num)list`;`prior:kenv`]SOURCE_LFP_RESOLVED_FRESH_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_ASSOC;LE_ADD] THEN MESON_TAC[LE_ADD;ADD_SYM];ASM_REWRITE_TAC[]]);;
let source_stored_resolved_fresh_frame_theorems=["SOURCE_LFP_RESOLVED_FRESH_FRAME",SOURCE_LFP_RESOLVED_FRESH_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RESOLVED FRESH FRAME VERIFIED] %s\n%!" name)source_stored_resolved_fresh_frame_theorems;;
