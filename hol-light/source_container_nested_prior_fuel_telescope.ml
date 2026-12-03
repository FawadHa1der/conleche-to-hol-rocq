(* The executed sequential field loop has finite support with all recursive
   callback obligations discharged by the simultaneous fuel induction. *)
open Con_leche;;
open Source_container_nested_prior_fuel_support;;
open Source_nested_resolved_walk;;
open Source_nested_fuel_support;;
open Source_nested_variable_walk;;
let SOURCE_CONTAINER_NEST_FIELDS_PRIOR_FINITE_SUPPORT = prove
 (`!S cval env phi r ctx blocks fuel prog base n j cur st ks nds body st' rel prior.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpPriorContainerCover prior env blocks /\
   source_lookupGrowth prior env /\ source_storedResolved prior env /\ source_resolutionCalls prior env r /\
   source_constsResolve prior cur /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog(base+j)rel /\
   source_nestedVariableTypes S cval env phi rel(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st' /\
   source_nestedTelescopeSteps S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog(base+j)nds
    (source_closedOccurrence ctx prog(base+j))rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`blocks:source_lfp_datum list`;`prior:kenv`]SOURCE_CONTAINER_NESTED_PRIOR_FUEL_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`prior:kenv`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`Level_eval phi(source_ctxSort ctx)`;
    `source_keysAll(source_nestedKeyUsable S cval env phi ctx)`;`base:num`;`j:num`;`cur:kexpr`;
    `st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;
    `rel:(num->V)->(num->V)->bool`]SOURCE_NEST_FIELDS_RESOLVED_STEPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];REWRITE_TAC[]]);;
let source_container_nested_prior_fuel_telescope_theorems=["SOURCE_CONTAINER_NEST_FIELDS_PRIOR_FINITE_SUPPORT",SOURCE_CONTAINER_NEST_FIELDS_PRIOR_FINITE_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRIOR FUEL TELESCOPE VERIFIED] %s\n%!" name)source_container_nested_prior_fuel_telescope_theorems;;
