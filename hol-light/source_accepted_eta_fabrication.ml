(* Accepted installed structures grade the exact source eta fabrication
   and reconstruct the major, with all fabricated constructor slots derived. *)
open Con_leche;;
open Spine_model;;
open Io_grade;;
open Source_syntax;;
open Source_nat_reduction;;
open Source_projection_types;;
open Source_installed_eta_builder;;
open Source_eta_fabrication_value;;
open Source_accepted_eta_target;;
let SOURCE_ACCEPTED_ETA_FAB_GRADED_VALUE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first m former reading installed phi us d rho tm major.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   reading=source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts /\ installed=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out /\
   source_nthOption cvs m=SOME former /\ caps_eta(source_blockCapsAt p1 m isRec) /\
   getAppFn tm=EConst(cv_name former)us /\
   LENGTH(getAppArgs tm)=caps_etaParams(source_blockCapsAt p1 m isRec) /\
   LENGTH us=LENGTH(cv_lparams former) /\
   source_towerSlotsAll installed(cv_name former)(caps_etaFields(source_blockCapsAt p1 m isRec)) /\
   GradedDenoted S reading installed(source_readAt d major)phi rho /\
   GIOMem S reading installed phi(source_readAt d tm)rho(interp S reading installed(source_readAt d major)phi rho) /\
   ~(interp S reading installed(source_readAt d major)phi rho=st_pt S) ==>
   GradedDenoted S reading installed
    (source_readAt d(mkAppN(EConst(caps_etaCtor(source_blockCapsAt p1 m isRec))us)
      (source_etaFabArgs(cv_name former)(getAppArgs tm)major(caps_etaFields(source_blockCapsAt p1 m isRec)))))phi rho /\
   interp S reading installed
    (source_readAt d(mkAppN(EConst(caps_etaCtor(source_blockCapsAt p1 m isRec))us)
      (source_etaFabArgs(cv_name former)(getAppArgs tm)major(caps_etaFields(source_blockCapsAt p1 m isRec)))))phi rho=
    interp S reading installed(source_readAt d major)phi rho`,

  let params=`MAP(\e. interp S reading installed(source_readAt d e)phi rho)(getAppArgs tm)` in
  let value=`interp S reading installed(source_readAt d major)phi rho` in
  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(spec SOURCE_ACCEPTED_ETA_TARGET []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `cnF:num` STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `Env_find installed(caps_etaCtor(source_blockCapsAt p1 m isRec))=
    SOME(CICtor ctor(source_bs_nP p1)cnF)` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(cv_lparams ctor)` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d tm=mkAppN(EConst(cv_name former)us)(MAP(source_readAt d)(getAppArgs tm))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S reading installed(source_readAt d tm)phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[GIOMem];ALL_TAC] THEN
  MP_TAC(ISPECL[`MAP(source_readAt d)(getAppArgs tm)`;`S:st_ops`;`reading:kname->(kname->num)->V`;
    `installed:kenv`;`phi:kname->num`;`rho:num->V`;`EConst(cv_name former)us`]GRADED_SPINE_INV) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[
    ASSUME `source_readAt d tm=mkAppN(EConst(cv_name former)us)(MAP(source_readAt d)(getAppArgs tm))`;
    GIOMem;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;SOURCE_PROJECTION_HEAD_RHO]
    (ASSUME `GIOMem S reading installed phi(source_readAt d tm)rho
      (interp S reading installed(source_readAt d major)phi rho)`)) THEN
  MP_TAC(spec SOURCE_ACCEPTED_INSTALLED_ETA_BUILDER [params,`params:V list`;value,`major:V`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_MAP];STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`reading:kname->(kname->num)->V`;`installed:kenv`;`phi:kname->num`;
    `d:num`;`rho:num->V`;`tm:kexpr`;`major:kexpr`;`cv_name former`;`us:klevel list`;
    `caps_etaCtor(source_blockCapsAt p1 m isRec)`;`caps_etaFields(source_blockCapsAt p1 m isRec)`;
    `ctor:constant_val`;`source_bs_nP p1`;`cnF:num`]SOURCE_ETA_FAB_GRADED_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_accepted_eta_fabrication_theorems=[
 "SOURCE_ACCEPTED_ETA_FAB_GRADED_VALUE",SOURCE_ACCEPTED_ETA_FAB_GRADED_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED ETA FABRICATION VERIFIED] %s\n%!" name)source_accepted_eta_fabrication_theorems;;
