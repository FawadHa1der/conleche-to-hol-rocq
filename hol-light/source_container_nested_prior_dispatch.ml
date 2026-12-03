(* Fresh container execution selects its installed datum and derives the
   field semantics and accepted-key invariant through both stack branches. *)
open Con_leche;;
open Source_nest_records;;
open Source_nest_frames;;

open Source_container_prior_nested;;
open Source_stored_resolved_fresh_named;;
open Source_stored_resolved_root_named;;
open Source_stored_resolved_group_usable;;
open Source_nested_container_run;;
open Source_nested_key_usable;;
open Source_stored_nested_selection;;
open Source_stored_fresh_named_support;;
open Source_stored_root_named_support;;
open Source_normal_walk_stack;;
open Source_container_depth_lower;;
open Source_stored_group_key_usable;;
open Source_nest_key_invariant;;
let SOURCE_CONTAINER_NESTED_PRIOR_DISPATCH = prove
 (`!S cval env phi r ctx blocks fuel prog kb offset n us ds np cs ni ty indices st out rel prior.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpPriorContainerCover prior env blocks /\
   source_lookupGrowth prior env /\ source_storedResolved prior env /\ source_resolutionCalls prior env r /\
   source_resolved prior n /\ ALL(source_constsResolve prior)ds /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_nestContainer ctx n=SOME(np,cs) /\ 0<np /\ LENGTH ds=np /\
   ALL(source_frame(source_hiAt ctx(LENGTH prog)))ds /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,ty) /\
   LENGTH indices=ni /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)indices /\
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog(source_hiAt ctx(LENGTH prog)+offset)rel /\
   source_nestedVariableTypes S cval env phi rel(source_hiAt ctx(LENGTH prog)+offset)
    (mkAppN(EConst n us)(APPEND ds indices)) /\
   (!prog' d rel' e before q. source_keysAll(source_nestedKeyUsable S cval env phi ctx)before /\ source_constsResolve prior e /\
     source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog' d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog' d 0 e before=INR q ==>
     source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND(SND q)) /\
     source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog' d(FST(SND q))
      (source_closedOccurrence ctx prog' d)rel') /\
   source_nestContNew ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np ty st=INR out ==>
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND out) /\
   source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog(source_hiAt ctx(LENGTH prog)+offset)
    (mkAppN(EConst n us)(APPEND ds indices))(source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog)+offset))rel`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_NEW_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame(source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))))ds` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_WALK_PARAMETER_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestInstType ctx(source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds)))(SourceNestKey n us ds)=INR(ni,ty)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_LOWER THEN EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN COND_CASES_TAC THEN
    REWRITE_TAC[LE_REFL;LENGTH;SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[LE_ADD;ADD_ASSOC];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `ctx:source_nest_ctx`;`n:kname`;`source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))`;`us:klevel list`;`ds:kexpr list`;
    `ni:num`;`ty:kexpr`;`grp:(kname#kexpr)list`;`np:num`;`cs:(constant_val#num)list`;`prior:kenv`]SOURCE_CONTAINER_PRIOR_NESTED_SYNTAX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `source_keysAll(source_nestedKeyUsable S cval env phi ctx)
    (SourceNestState(source_stateKeys st)(APPEND(MAP(\p:kname#kexpr. SourceNestKey(FST p)us ds)grp)(source_stateActive st))(source_stateCtorNfs st))`
    ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_KEYS_ALL_REKEY THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))+offset=source_hiAt ctx 0+(LENGTH prog+offset)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC];ALL_TAC] THEN
  ASM_CASES_TAC `source_rootParams ctx ds` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NEST_WALK_STACK;ASSUME `source_rootParams ctx ds`;LENGTH]) THEN ASSUME_TAC(ASSUME `source_rootParams ctx ds`) THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`us:klevel list`;`ds:kexpr list`;
      `grp:(kname#kexpr)list`;`source_hiAt ctx 0`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;
      `REVERSE(source_groupNews us ds(source_hiAt ctx 0)(grp:(kname#kexpr)list))`;
      `SourceNestState(source_stateKeys st)(APPEND(MAP(\p:kname#kexpr. SourceNestKey(FST p)us ds)grp)(source_stateActive st))(source_stateCtorNfs st)`;
      `st1:source_nest_state`;`prog:source_nest_hole list`;`source_nestedKeyUsable S cval env phi ctx`;`n:kname`;`source_lfpMember D n`;
      `ni:num`;`ty:kexpr`;`source_nestFrameMates ctx n`;`indices:kexpr list`;`LENGTH(prog:source_nest_hole list)+offset`;
      `rel:(num->V)->(num->V)->bool`;`prior:kenv`]SOURCE_LFP_RESOLVED_ROOT_NAMED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;GSYM ADD_ASSOC;LE_ADD] THEN NO_TAC) THEN ASM_MESON_TAC[];STRIP_TAC] THEN
    SUBGOAL_THEN `ALL(\p:kname#kexpr. source_nestedKeyUsable S cval env phi ctx(SourceNestKey(FST p)us ds))grp` ASSUME_TAC THENL
     [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`us:klevel list`;`ds:kexpr list`;
       `grp:(kname#kexpr)list`;`source_hiAt ctx 0`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;
       `REVERSE(source_groupNews us ds(source_hiAt ctx 0)(grp:(kname#kexpr)list))`;
       `SourceNestState(source_stateKeys st)(APPEND(MAP(\p:kname#kexpr. SourceNestKey(FST p)us ds)grp)(source_stateActive st))(source_stateCtorNfs st)`;
       `st1:source_nest_state`;`source_nestedKeyUsable S cval env phi ctx`;`n:kname`;`source_lfpMember D n`;
       `ni:num`;`ty:kexpr`;`source_nestFrameMates ctx n`;`prior:kenv`]SOURCE_LFP_RESOLVED_GROUP_USABLE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;GSYM ADD_ASSOC;LE_ADD] THEN NO_TAC) THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]];ALL_TAC] THEN
    ASM_REWRITE_TAC[SND] THEN MATCH_MP_TAC SOURCE_NESTED_USABLE_CACHE_ACCEPT THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NEST_WALK_STACK;ASSUME `~source_rootParams ctx ds`]) THEN ASSUME_TAC(ASSUME `~source_rootParams ctx ds`) THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`us:klevel list`;`ds:kexpr list`;
      `grp:(kname#kexpr)list`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;
      `APPEND(REVERSE(source_groupNews us ds(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))grp))prog`;
      `SourceNestState(source_stateKeys st)(APPEND(MAP(\p:kname#kexpr. SourceNestKey(FST p)us ds)grp)(source_stateActive st))(source_stateCtorNfs st)`;
      `st1:source_nest_state`;`prog:source_nest_hole list`;`source_nestedKeyUsable S cval env phi ctx`;`n:kname`;`source_lfpMember D n`;
      `ni:num`;`ty:kexpr`;`source_nestFrameMates ctx n`;`indices:kexpr list`;`offset:num`;
      `rel:(num->V)->(num->V)->bool`;`prior:kenv`]SOURCE_LFP_RESOLVED_FRESH_NAMED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;GSYM ADD_ASSOC;LE_ADD] THEN NO_TAC) THEN ASM_MESON_TAC[];STRIP_TAC] THEN
    ASM_REWRITE_TAC[SND] THEN MATCH_MP_TAC SOURCE_KEYS_ALL_REKEY THEN ASM_REWRITE_TAC[]]);;
let source_container_nested_prior_dispatch_theorems=["SOURCE_CONTAINER_NESTED_PRIOR_DISPATCH",SOURCE_CONTAINER_NESTED_PRIOR_DISPATCH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRIOR DISPATCH VERIFIED] %s\n%!" name)source_container_nested_prior_dispatch_theorems;;
