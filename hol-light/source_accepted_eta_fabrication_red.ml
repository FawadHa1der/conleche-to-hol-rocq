(* Actual infer-only and weak-head-normalization calls establish the type
   membership used by accepted eta fabrication. The source scope check
   supplies frame and leaf provenance for the returned term. *)
open Con_leche;;
open Source_claims;;
open Source_context;;
open Source_io_normal_member;;
open Source_knot_shapes;;
open Source_semantic_services;;
open Source_unit_execution;;
open Source_major_sound;;
open Source_major;;
open Source_accepted_eta_fabrication;;
let SOURCE_ACCEPTED_ETA_FAB_RED = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first m former reading installed phi us coreMode fuel d ty tm major.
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
   source_callsSound S reading installed phi(source_pureKnot coreMode fuel) /\
   source_call_inferio(source_pureKnot coreMode fuel)installed d major=INR ty /\
   source_call_whnf(source_pureKnot coreMode fuel)installed d ty=INR tm /\
   source_scopeAllowed d (mkAppN(EConst(caps_etaCtor(source_blockCapsAt p1 m isRec))us)(source_etaFabArgs(cv_name former)(getAppArgs tm)major(caps_etaFields(source_blockCapsAt p1 m isRec))))major ==>
   source_redClaim S reading installed phi d major (mkAppN(EConst(caps_etaCtor(source_blockCapsAt p1 m isRec))us)(source_etaFabArgs(cv_name former)(getAppArgs tm)major(caps_etaFields(source_blockCapsAt p1 m isRec))))`,

  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ioClaim S reading installed phi d major ty /\
    source_redClaim S reading installed phi d ty tm` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d (mkAppN(EConst(caps_etaCtor(source_blockCapsAt p1 m isRec))us)(source_etaFabArgs(cv_name former)(getAppArgs tm)major(caps_etaFields(source_blockCapsAt p1 m isRec)))) /\ source_leavesSub (mkAppN(EConst(caps_etaCtor(source_blockCapsAt p1 m isRec))us)(source_etaFabArgs(cv_name former)(getAppArgs tm)major(caps_etaFields(source_blockCapsAt p1 m isRec))))major` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SCOPE_ALLOWED_FRAME];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`reading:kname->(kname->num)->V`;`installed:kenv`;`phi:kname->num`;
    `d:num`;`major:kexpr`;`ty:kexpr`;`tm:kexpr`]SOURCE_IO_NORMAL_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_KNOT_WHNF_PI_SHAPE;SOURCE_UNIT_FORMER_NONPI];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(MP_TAC o SPECL[`Gamma:kexpr list`;`rho:num->V`]))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(spec SOURCE_ACCEPTED_ETA_FAB_GRADED_VALUE []) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let source_accepted_eta_fabrication_red_theorems=[
 "SOURCE_ACCEPTED_ETA_FAB_RED",SOURCE_ACCEPTED_ETA_FAB_RED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED ETA FABRICATION RED VERIFIED] %s\n%!" name)source_accepted_eta_fabrication_red_theorems;;
