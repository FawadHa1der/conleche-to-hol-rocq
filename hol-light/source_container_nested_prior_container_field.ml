(* Actual cache reuse and fresh group checking establish the named field
   semantics after the source container guards and parameter split. *)
open Con_leche;;
open Source_block_constructors;;
open Source_nest_records;;

open Source_positivity_container_positive;;
open Source_canonical_return_head;;
open Source_container_nested_prior_dispatch;;
open Source_resolution_syntax;;
open Source_nested_fresh_dispatch;;
open Source_nested_container_run;;
open Source_nested_key_usable;;
open Source_container_type_frames;;
open Source_former_parameters;;
let SOURCE_CONTAINER_NESTED_PRIOR_KEY_GATE_FIELD = prove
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
   source_nestContKey ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np ty st=INR out ==>
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND out) /\
   source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog(source_hiAt ctx(LENGTH prog)+offset)
    (mkAppN(EConst n us)(APPEND ds indices))(source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog)+offset))rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestContKey ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np ty st=INR out` THEN
  REWRITE_TAC[SOURCE_NEST_CONT_KEY_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[SND] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
      `st:source_nest_state`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`prog:source_nest_hole list`;
      `LENGTH(prog:source_nest_hole list)+offset`;`indices:kexpr list`;`rel:(num->V)->(num->V)->bool`;`ni:num`;`ty:kexpr`]
      SOURCE_NESTED_USABLE_CACHE_REUSE) THEN
    REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC]) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`blocks:source_lfp_datum list`;`fuel:num`;`prog:source_nest_hole list`;`kb:num`;`offset:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`;`indices:kexpr list`;`st:source_nest_state`;`out:source_nest_kind#source_nest_state`;`rel:(num->V)->(num->V)->bool`;`prior:kenv`]SOURCE_CONTAINER_NESTED_PRIOR_DISPATCH) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CONTAINER_NESTED_PRIOR_CONTAINER_FIELD = prove
 (`!S cval env phi r ctx blocks fuel prog kb offset n us args st out rel prior.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpPriorContainerCover prior env blocks /\
   source_lookupGrowth prior env /\ source_storedResolved prior env /\ source_resolutionCalls prior env r /\
   source_resolved prior n /\ ALL(source_constsResolve prior)args /\
   ~MEM n(source_ctxNames ctx) /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(mkAppN(EConst n us)args) /\
   source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks /\
   ALL(source_frame(source_hiAt ctx(LENGTH prog)+offset))args /\
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog(source_hiAt ctx(LENGTH prog)+offset)rel /\
   source_nestedVariableTypes S cval env phi rel(source_hiAt ctx(LENGTH prog)+offset)
    (mkAppN(EConst n us)args) /\
   (!prog' d rel' e before q. source_keysAll(source_nestedKeyUsable S cval env phi ctx)before /\ source_constsResolve prior e /\
     source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog' d rel' /\
     source_nestedVariableTypes S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog' d 0 e before=INR q ==>
     source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND(SND q)) /\
     source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog' d(FST(SND q))
      (source_closedOccurrence ctx prog' d)rel') /\
   source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR out ==>
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND out) /\
   source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog(source_hiAt ctx(LENGTH prog)+offset)
    (mkAppN(EConst n us)args)(source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog)+offset))rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR out` THEN
  REWRITE_TAC[SOURCE_NEST_CONT_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<np` ASSUME_TAC THENL
   [MP_TAC(SPECL[`mkAppN(EConst n us)(args:kexpr list)`;`n:kname`;`us:klevel list`;`source_ctxNames ctx`;
      `source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`np:num`]
     SOURCE_OCCURRING_CONTAINER_POSITIVE) THEN
    ASM_REWRITE_TAC[SOURCE_MKAPPN_HEAD;SOURCE_MKAPPN_ARGS;getAppFn;getAppArgs;APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))(source_take np(args:kexpr list))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_ARGUMENT_FRAMES THEN EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))+offset` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;`blocks:source_lfp_datum list`;`fuel:num`;`prog:source_nest_hole list`;`kb:num`;`offset:num`;`n:kname`;`us:klevel list`;`source_take np(args:kexpr list)`;`np:num`;`cs:(constant_val#num)list`;`ni:num`;`ty:kexpr`;`source_drop np(args:kexpr list)`;`st:source_nest_state`;`out:source_nest_kind#source_nest_state`;`rel:(num->V)->(num->V)->bool`;`prior:kenv`]SOURCE_CONTAINER_NESTED_PRIOR_KEY_GATE_FIELD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;SOURCE_DROP_LENGTH;SOURCE_TAKE_DROP;ADD_SUB2;LE_ADD] THEN ASM_MESON_TAC[SOURCE_RESOLVE_TAKE];REWRITE_TAC[SOURCE_TAKE_DROP]]);;
let source_container_nested_prior_container_field_theorems=[
 "SOURCE_CONTAINER_NESTED_PRIOR_KEY_GATE_FIELD",SOURCE_CONTAINER_NESTED_PRIOR_KEY_GATE_FIELD;
 "SOURCE_CONTAINER_NESTED_PRIOR_CONTAINER_FIELD",SOURCE_CONTAINER_NESTED_PRIOR_CONTAINER_FIELD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRIOR CONTAINER FIELD VERIFIED] %s\n%!" name)source_container_nested_prior_container_field_theorems;;
