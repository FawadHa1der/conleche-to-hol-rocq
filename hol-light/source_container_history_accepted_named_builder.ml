(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Accepted nonrecursive source stages build the full named constructor
   application at actual projected fields. Raw prefix typing, normalized
   field slots and exact reconstruction are derived together. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_context;;
open Source_container_history_accepted_single_builder;;
open Source_container_history_nonrecursive_ctor_accepted;;
open Source_container_history_nonrecursive_ctor_data;;
open Source_ctor_accepted_calls;;
open Source_container_history_ctor_accepted_parameter_equiv;;
open Source_ctor_parameter_fit;;
open Source_ctor_parameter_exists;;
open Source_ctor_parameter_parts;;
open Source_declaration_semantics;;
open Source_named_fitted_builder;;
open Source_ctor_universe_values;;
let SOURCE_CONTAINER_HISTORY_NONRECURSIVE_NAMED_CTOR_BUILDER = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first cv nf j ks closed m phi us values iw idx major.
   let psi=Level_substFn phi(cv_lparams cv)us in
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault allouts m[])j=SOME(ks,closed) /\
   source_spineFit S cval(source_flattenEnv base)psi(\i. st_empty S)
    (source_formerParameters(source_bs_nP p)first)values /\
   source_recordedFields ctx p1 allouts m=[source_readCtorFields(source_hiAt ctx 0)nf closed] /\
   st_mem S major(source_blockFibre S cval(source_flattenEnv base)psi(Level_eval psi(source_ctxSort ctx))iw
     (source_recordedCarrierFrame S cval(source_flattenEnv base)psi ctx(\i. st_empty S)values iws p1 allouts)
     [source_readCtorFields(source_hiAt ctx 0)nf closed](source_recordedResults ctx p1 allouts m)idx) /\
   ~(major=st_pt S) ==>
   spine_slots S(source_namedRecordedCtor S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf j closed psi)
    (APPEND values (MAP(\i. st_field S(SUC i)major)(source_indices nf))) /\
   spine_apps S(source_namedRecordedCtor S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf j closed psi)
    (APPEND values (MAP(\i. st_field S(SUC i)major)(source_indices nf)))=major`,
  let inst=`Level_substFn phi(cv_lparams cv)us` in
  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  let call=`source_checkSumCtor(source_core mode)out out(cv_name(source_ms_cvT(source_blockMemberAt p1 m)))
    (source_ctxLps ctx)(source_ctxNumParams ctx)(LENGTH(source_contextIndices ctx m))
    (source_bs_resSort p1)(source_bs_isProp p1)(source_bs_large p1)cv nf cvTa=INR checked` in
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(spec SOURCE_CONTAINER_HISTORY_NONRECURSIVE_ACCEPTED_SINGLE_BUILDER [inst,`phi:kname->num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(spec SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CONSTRUCTOR_DATA
    [`allouts:((source_nest_kind list#kexpr)list)list`,`outs:((source_nest_kind list#kexpr)list)list`;
     `rootst:source_nest_state`,`st:source_nest_state`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(spec SOURCE_CONTAINER_HISTORY_NONRECURSIVE_ACCEPTED_CONSTRUCTOR []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th->ASSUME_TAC(SPECL[inst;`\i:num. st_empty S`]th))] THEN
  MP_TAC(spec SOURCE_ACCEPTED_CTOR_CALL
    [`source_core mode`,`r:source_calls`;`source_flattenEnv base`,`env:kenv`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
  (fun goal->ASSUME_TAC(CONJUNCT1(MATCH_MP SOURCE_SUM_CTOR_PARAMETER_CHECKS(ASSUME call)))goal) THEN
  MP_TAC(MATCH_MP SOURCE_SUM_CTOR_PARAMETER_PARTS(ASSUME call)) THEN
  DISCH_THEN(X_CHOOSE_THEN `params:kexpr list`(X_CHOOSE_THEN `tail:kexpr`
    (X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `raw:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_formerParameters(source_ctxNumParams ctx)cv=params` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_PARAMETER_FIELDS THEN EXISTS_TAC `tail:kexpr` THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out
    (Level_substFn phi(cv_lparams cv)us)(\i. st_empty S)(source_formerParameters(source_ctxNumParams ctx)cv)values` ASSUME_TAC THENL
   [MP_TAC(spec SOURCE_CONTAINER_HISTORY_NONRECURSIVE_CTOR_PARAMETER_EQUIV [inst,`phi:kname->num`;`\i:num. st_empty S`,`rho:num->V`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `source_formerParameters(source_ctxNumParams ctx)cv=params`]) THEN
  SUBGOAL_THEN `GradedDenoted S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out
    (cv_type cv)(Level_substFn phi(cv_lparams cv)us)(\i. st_empty S)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs`;
      `out:kenv`;inst;`source_core mode`;`cv:constant_val`;`\i:num. st_empty S`]SOURCE_DECLARATION_TYPE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];SIMP_TAC[SOURCE_GRADEDTY]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv base`;
    `source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs`;`out:kenv`;`ctx:source_nest_ctx`;
    `iws:(kname->num)->num->num`;`p1:source_block_shape`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `cv:constant_val`;`nf:num`;`j:num`;`closed:kexpr`;inst;`values:V list`;
    `MAP(\i. st_field S(SUC i)major)(source_indices nf)`;`params:kexpr list`;`tail:kexpr`]
    SOURCE_NAMED_RECORDED_FITTED_SLOTS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_DECLARED_SUBST_RESTRICT] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]]);;
let source_container_history_accepted_named_builder_theorems=[
 "SOURCE_CONTAINER_HISTORY_NONRECURSIVE_NAMED_CTOR_BUILDER",SOURCE_CONTAINER_HISTORY_NONRECURSIVE_NAMED_CTOR_BUILDER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED NAMED BUILDER VERIFIED] %s\n%!" name)source_container_history_accepted_named_builder_theorems;;
