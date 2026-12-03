(* The actual successful typed eta branch is sound for a selected
   accepted installed structure, including the branch that keeps the major. *)
open Con_leche;;
open Source_claims;;
open Source_major_eta_execution;;
open Source_accepted_eta_fabrication_red;;
let SOURCE_ACCEPTED_MAJOR_ETA_TYPED = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first m former reading installed phi callerMode coreMode fuel d rl cvj cnP major next.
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
   source_callsSound S reading installed phi(source_pureKnot coreMode fuel) /\
   source_majorTyped callerMode(source_pureKnot coreMode fuel)installed d SourceMajorEta rl cvj cnP
    (cv_name former)former(source_blockCapsAt p1 m isRec)major=INR next ==>
   source_redClaim S reading installed phi d major next`,

  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`callerMode:source_mode`;`source_pureKnot coreMode fuel`;`installed:kenv`;`d:num`;
    `rl:rec_rule`;`cvj:constant_val`;`cnP:num`;`cv_name former`;`former:constant_val`;
    `source_blockCapsAt p1 m isRec`;`major:kexpr`;`next:kexpr`]SOURCE_MAJOR_ETA_TYPED_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `tm:kexpr`(X_CHOOSE_THEN `us:klevel list` STRIP_ASSUME_TAC)))) THENL
   [ASM_REWRITE_TAC[SOURCE_RED_REFL];ALL_TAC] THEN
  MP_TAC(spec SOURCE_ACCEPTED_ETA_FAB_RED []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]]);;
let source_accepted_major_eta_theorems=[
 "SOURCE_ACCEPTED_MAJOR_ETA_TYPED",SOURCE_ACCEPTED_MAJOR_ETA_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED MAJOR ETA VERIFIED] %s\n%!" name)source_accepted_major_eta_theorems;;
