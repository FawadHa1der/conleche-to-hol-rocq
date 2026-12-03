(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Actual accepted constructor stages establish the stronger construction
   invariant used by eta preparation, without a fabricated-slot premise. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_eta_build_family;;
open Source_container_history_installed_eta_builder;;
open Source_accepted_eta_target;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_BUILD_FAMILY = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first m former reading installed.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first /\
   reading=source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts /\ installed=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out /\
   source_nthOption cvs m=SOME former ==>
   source_etaBuildFamily S reading installed(cv_name former)former(source_blockCapsAt p1 m isRec)`,

  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ETA_BUILD_FAMILY] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(spec SOURCE_ACCEPTED_ETA_TARGET []) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC[`ctor:constant_val`;`source_bs_nP p1`;`nf:num`] THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(spec SOURCE_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_BUILDER []) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]]);;
let source_container_history_accepted_eta_build_family_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_BUILD_FAMILY",SOURCE_CONTAINER_HISTORY_ACCEPTED_INSTALLED_ETA_BUILD_FAMILY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED ETA BUILD FAMILY VERIFIED] %s\n%!" name)source_container_history_accepted_eta_build_family_theorems;;
