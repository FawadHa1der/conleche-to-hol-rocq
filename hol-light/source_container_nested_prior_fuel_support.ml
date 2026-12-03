(* Simultaneous induction closes every recursive callback: cache usability
   is preserved by every run, and typed results have actual finite support. *)
open Con_leche;;
open Source_inference;;
open Source_nest_walk;;

open Source_container_nested_prior_state_step;;
open Source_container_nested_prior_semantic_step;;
open Source_container_nested_prior_container_keys;;
open Source_nested_semantic_step;;
open Source_nested_walk_state;;
open Source_nested_container_keys;;
let SOURCE_CONTAINER_NESTED_PRIOR_FUEL_SUPPORT = prove
 (`!fuel S cval env phi r ctx blocks prior.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpPriorContainerCover prior env blocks /\
   source_lookupGrowth prior env /\ source_storedResolved prior env /\ source_resolutionCalls prior env r /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks ==>
   (!prog d kb e st q. source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\ source_constsResolve prior e /\
     source_nestPos r env ctx fuel prog d kb e st=INR q ==>
     source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND(SND q))) /\
   (!prog d kb e st q rel. source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\ source_constsResolve prior e /\
     source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog d rel /\
     source_nestedVariableTypes S cval env phi rel d e /\ source_nestPos r env ctx fuel prog d kb e st=INR q ==>
     source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog d(FST(SND q))
      (source_closedOccurrence ctx prog d)rel)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "fuel_induction") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "fuel_induction"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`blocks:source_lfp_datum list`;`prior:kenv`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(CONJUNCTS_THEN2(LABEL_TAC "state_induction")(LABEL_TAC "field_induction"))] THEN
  SUBGOAL_THEN `!prog d kb e st q. source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\ source_constsResolve prior e /\
     source_nestPos r env ctx(SUC fuel)prog d kb e st=INR q ==>
     source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND(SND q))` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC[`prog:source_nest_hole list`;`d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;
      `q:source_nest_kind#(kexpr#source_nest_state)`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n us args res. source_resolved prior n /\ ALL(source_constsResolve prior)args /\
      ~MEM n(source_ctxNames ctx) /\
      source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(mkAppN(EConst n us)args) /\ source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR res ==>
      source_keysAll(source_nestedKeyUsable S cval env phi ctx)(SND res)` ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC[`n:kname`;`us:klevel list`;`args:kexpr list`;`res:source_nest_kind#source_nest_state`] THEN STRIP_TAC THEN
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
        `blocks:source_lfp_datum list`;`fuel:num`;`prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;
        `args:kexpr list`;`st:source_nest_state`;`res:source_nest_kind#source_nest_state`;`prior:kenv`]SOURCE_CONTAINER_NESTED_PRIOR_CONTAINER_KEYS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];REWRITE_TAC[]];ALL_TAC] THEN
    MP_TAC(SPECL[`source_keysAll(source_nestedKeyUsable S cval env phi ctx)`;`fuel:num`;`r:source_calls`;`env:kenv`;
      `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;
      `q:source_nest_kind#(kexpr#source_nest_state)`;`prior:kenv`]SOURCE_CONTAINER_NEST_POS_PRIOR_STATE_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];REWRITE_TAC[]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`prog:source_nest_hole list`;`d:num`;`kb:num`;`e:kexpr`;
    `st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;`rel:(num->V)->(num->V)->bool`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
    `blocks:source_lfp_datum list`;`fuel:num`;`prog:source_nest_hole list`;`d:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;
    `q:source_nest_kind#(kexpr#source_nest_state)`;`rel:(num->V)->(num->V)->bool`;`prior:kenv`]SOURCE_CONTAINER_NESTED_PRIOR_SEMANTIC_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];REWRITE_TAC[]]);;
let source_container_nested_prior_fuel_support_theorems=["SOURCE_CONTAINER_NESTED_PRIOR_FUEL_SUPPORT",SOURCE_CONTAINER_NESTED_PRIOR_FUEL_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRIOR FUEL SUPPORT VERIFIED] %s\n%!" name)source_container_nested_prior_fuel_support_theorems;;
