(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_anyfuel_container_history_accepted_carrier_members;;
open Source_anyfuel_container_history_accepted_named_builder;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_block_parameter_fit;;
open Source_block_telescope;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_carrier_members;;
open Source_container_history_accepted_named_builder;;
open Source_container_history_named_eta_builder;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_ctor_sums;;
open Source_former_slots;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_NAMED_ETA_BUILDER = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel allouts rootst iws first cv nf j ks closed m former phi us values major.
   let psi=Level_substFn phi(cv_lparams cv)us in
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault allouts m[])j=SOME(ks,closed) /\
   source_nthOption cvs m=SOME former /\ source_contextIndices ctx m=[] /\
   LENGTH values=source_ctxNumParams ctx /\
   spine_slots S(source_namedFormer S cval(source_flattenEnv base)ctx former iws
     (source_recordedFields ctx p1 allouts)(source_recordedResults ctx p1 allouts)m psi)values /\
   st_IsTy S(spine_apps S(source_namedFormer S cval(source_flattenEnv base)ctx former iws
     (source_recordedFields ctx p1 allouts)(source_recordedResults ctx p1 allouts)m psi)values) /\
   st_mem S major(spine_apps S(source_namedFormer S cval(source_flattenEnv base)ctx former iws
     (source_recordedFields ctx p1 allouts)(source_recordedResults ctx p1 allouts)m psi)values) /\
   source_recordedFields ctx p1 allouts m=[source_readCtorFields(source_hiAt ctx 0)nf closed] /\
   ~(major=st_pt S) ==>
   spine_slots S(source_namedRecordedCtor S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf j closed psi)
    (APPEND values (MAP(\i. st_field S(SUC i)major)(source_indices nf))) /\
   spine_apps S(source_namedRecordedCtor S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts cv nf j closed psi)
    (APPEND values (MAP(\i. st_field S(SUC i)major)(source_indices nf)))=major`,

  let inst=`Level_substFn phi(cv_lparams cv)us` in
  let idx=`source_tupW S((iws:(kname->num)->num->num)(Level_substFn phi(cv_lparams cv)us)m)[]` in
  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(former:constant_val)cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_formerParameters(source_ctxNumParams ctx)former)=source_ctxNumParams ctx` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BLOCK_INDS_PARAMETERS_LENGTH];ALL_TAC] THEN
  MP_TAC(spec SOURCE_NAMED_FORMER_SLOTS
    [`source_flattenEnv base`,`env:kenv`;`former:constant_val`,`cv:constant_val`;
     `source_recordedFields ctx p1 allouts`,`fields:num->(kexpr list)list`;
     `source_recordedResults ctx p1 allouts`,`results:num->(kexpr list)list`;
     inst,`phi:kname->num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `source_callsSound S cval(source_flattenEnv base)(Level_substFn phi(cv_lparams cv)us)(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval(source_flattenEnv base)(Level_substFn phi(cv_lparams cv)us)(\i. st_empty S)
    (source_formerParameters(source_bs_nP p)first)values` ASSUME_TAC THENL
   [MP_TAC(spec SOURCE_ACCEPTED_STORED_PARAMETER_FIT
     [`source_flattenEnv base`,`env:kenv`;inst,`phi:kname->num`;`source_pureKnot mode anyFuel`,`r:source_calls`;
      `former:constant_val`,`cv:constant_val`;`\i:num. st_empty S`,`rho:num->V`;`values:V list`,`xs:V list`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S major(st_app S(source_acceptedCarrier S cval(source_flattenEnv base)(Level_substFn phi(cv_lparams cv)us)ctx
    (\i. st_empty S)values(iws(Level_substFn phi(cv_lparams cv)us))
    (source_recordedFields ctx p1 allouts)(source_recordedResults ctx p1 allouts)m)
    (source_tupW S(iws(Level_substFn phi(cv_lparams cv)us)m)[]))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMER_AT_NO_INDICES];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(source_tupW S(iws(Level_substFn phi(cv_lparams cv)us)m)[])
    (source_acceptedIndexSpace S cval(source_flattenEnv base)(Level_substFn phi(cv_lparams cv)us)ctx
      (\i. st_empty S)values(iws(Level_substFn phi(cv_lparams cv)us))m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_EMPTY_INDEX_MEMBER];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S major(source_blockFibre S cval(source_flattenEnv base)(Level_substFn phi(cv_lparams cv)us)
    (Level_eval(Level_substFn phi(cv_lparams cv)us)(source_ctxSort ctx))(iws(Level_substFn phi(cv_lparams cv)us)m)
    (source_recordedCarrierFrame S cval(source_flattenEnv base)(Level_substFn phi(cv_lparams cv)us)ctx
      (\i. st_empty S)values iws p1 allouts)[source_readCtorFields(source_hiAt ctx 0)nf closed]
    (source_recordedResults ctx p1 allouts m)(source_tupW S(iws(Level_substFn phi(cv_lparams cv)us)m)[]))` ASSUME_TAC THENL
   [MP_TAC(spec SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_NONRECURSIVE_CARRIER_MEMBERS
      [`allouts:((source_nest_kind list#kexpr)list)list`,`outs:((source_nest_kind list#kexpr)list)list`;
       `rootst:source_nest_state`,`st:source_nest_state`;inst,`phi:kname->num`;
       `\i:num. st_empty S`,`rho:num->V`;idx,`idx:V`;`major:V`,`z:V`]) THEN
    ASM_SIMP_TAC[Source_ctor_sums.SOURCE_BLOCK_FIBRE_MEMBERS];ALL_TAC] THEN
  MP_TAC(spec SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_NAMED_CTOR_BUILDER
    [`(iws:(kname->num)->num->num)(Level_substFn phi(cv_lparams cv)us)m`,`iw:num`;idx,`idx:V`]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_anyfuel_container_history_named_eta_builder_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_NAMED_ETA_BUILDER",SOURCE_ANYFUEL_CONTAINER_HISTORY_NONRECURSIVE_NAMED_ETA_BUILDER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_named_eta_builder_theorems;;
