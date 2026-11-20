(* Exact active/accepted-key gates and container guards preserve semantic
   key usability, independently of any caller valuation or source frame. *)
open Con_leche;;
open Source_nested_prior_fresh_keys;;
open Source_resolution_syntax;;
open Source_nested_fresh_keys;;
open Source_nested_container_run;;
let SOURCE_NESTED_PRIOR_KEY_GATE_KEYS = prove
 (`!S cval env phi r ctx blocks fuel prog kb n us ds np cs ni ty st out prior.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpFormerCover prior blocks /\
   source_lookupGrowth prior env /\ source_storedResolved prior env /\ source_resolutionCalls prior env r /\
   source_resolved prior n /\ ALL(source_constsResolve prior)ds /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_nestContainer ctx n=SOME(np,cs) /\ LENGTH ds=np /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,ty) /\
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   (!prog' d e before q. source_keysAll(source_nestedKeyUsable S cval env phi ctx)before /\ source_constsResolve prior e /\
     source_nestPos r env ctx fuel prog' d 0 e before=INR q ==>
     source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND(SND q))) /\
   (!prog' d rel' e before q. source_keysAll(source_nestedKeyUsable S cval env phi ctx)before /\ source_constsResolve prior e /\
     source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog' d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog' d 0 e before=INR q ==>
     source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND(SND q)) /\
     source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog' d(FST(SND q))
      (source_closedOccurrence ctx prog' d)rel') /\
   source_nestContKey ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np ty st=INR out ==>
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestContKey ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np ty st=INR out` THEN
  REWRITE_TAC[SOURCE_NEST_CONT_KEY_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[SND];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`blocks:source_lfp_datum list`;`fuel:num`;`prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`;`st:source_nest_state`;`out:source_nest_kind#source_nest_state`;`prior:kenv`]SOURCE_NESTED_PRIOR_FRESH_KEYS) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NESTED_PRIOR_CONTAINER_KEYS = prove
 (`!S cval env phi r ctx blocks fuel prog kb n us args st out prior.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpFormerCover prior blocks /\
   source_lookupGrowth prior env /\ source_storedResolved prior env /\ source_resolutionCalls prior env r /\
   source_resolved prior n /\ ALL(source_constsResolve prior)args /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   (!prog' d e before q. source_keysAll(source_nestedKeyUsable S cval env phi ctx)before /\ source_constsResolve prior e /\
     source_nestPos r env ctx fuel prog' d 0 e before=INR q ==>
     source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND(SND q))) /\
   (!prog' d rel' e before q. source_keysAll(source_nestedKeyUsable S cval env phi ctx)before /\ source_constsResolve prior e /\
     source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog' d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog' d 0 e before=INR q ==>
     source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND(SND q)) /\
     source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog' d(FST(SND q))
      (source_closedOccurrence ctx prog' d)rel') /\
   source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR out ==>
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR out` THEN
  REWRITE_TAC[SOURCE_NEST_CONT_RUN] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`blocks:source_lfp_datum list`;`fuel:num`;`prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`source_take np(args:kexpr list)`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`;`st:source_nest_state`;`out:source_nest_kind#source_nest_state`;`prior:kenv`]SOURCE_NESTED_PRIOR_KEY_GATE_KEYS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD] THEN ASM_MESON_TAC[SOURCE_RESOLVE_TAKE];REWRITE_TAC[]]);;
let source_nested_prior_container_keys_theorems=[
 "SOURCE_NESTED_PRIOR_KEY_GATE_KEYS",SOURCE_NESTED_PRIOR_KEY_GATE_KEYS;
 "SOURCE_NESTED_PRIOR_CONTAINER_KEYS",SOURCE_NESTED_PRIOR_CONTAINER_KEYS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRIOR CONTAINER KEYS VERIFIED] %s\n%!" name)source_nested_prior_container_keys_theorems;;
