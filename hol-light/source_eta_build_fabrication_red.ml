(* Actual infer/whnf callbacks feed the eta construction invariant;
   the source scope test then yields the complete reduction claim. *)
open Con_leche;;
open Source_claims;;
open Source_context;;
open Source_io_normal_member;;
open Source_knot_shapes;;
open Source_semantic_services;;
open Source_unit_execution;;
open Source_major_sound;;
open Source_major;;
open Source_eta_build_fabrication;;
let SOURCE_ETA_BUILD_FAB_RED = prove
 (`!S cval env phi coreMode fuel d ty tm major tn us former caps.
   SetTheory S /\ source_etaBuildFamily S cval env tn former caps /\ caps_eta caps /\
   getAppFn tm=EConst tn us /\ LENGTH(getAppArgs tm)=caps_etaParams caps /\
   LENGTH us=LENGTH(cv_lparams former) /\ source_towerSlotsAll env tn(caps_etaFields caps) /\
   source_callsSound S cval env phi(source_pureKnot coreMode fuel) /\
   source_call_inferio(source_pureKnot coreMode fuel)env d major=INR ty /\
   source_call_whnf(source_pureKnot coreMode fuel)env d ty=INR tm /\
   source_scopeAllowed d (mkAppN(EConst(caps_etaCtor caps)us)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps)))major ==>
   source_redClaim S cval env phi d major (mkAppN(EConst(caps_etaCtor caps)us)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps)))`,
  let spec th changes=SPECL(List.map(vsubst changes)(fst(strip_forall(concl th))))th in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ioClaim S cval env phi d major ty /\
    source_redClaim S cval env phi d ty tm` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d (mkAppN(EConst(caps_etaCtor caps)us)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps))) /\ source_leavesSub (mkAppN(EConst(caps_etaCtor caps)us)(source_etaFabArgs tn(getAppArgs tm)major(caps_etaFields caps)))major` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SCOPE_ALLOWED_FRAME];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `d:num`;`major:kexpr`;`ty:kexpr`;`tm:kexpr`]SOURCE_IO_NORMAL_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_KNOT_WHNF_PI_SHAPE;SOURCE_UNIT_FORMER_NONPI];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(MP_TAC o SPECL[`Gamma:kexpr list`;`rho:num->V`]))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(spec SOURCE_ETA_BUILD_FAB_GRADED_VALUE []) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let source_eta_build_fabrication_red_theorems=["SOURCE_ETA_BUILD_FAB_RED",SOURCE_ETA_BUILD_FAB_RED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ETA BUILD FABRICATION RED VERIFIED] %s\n%!" name)source_eta_build_fabrication_red_theorems;;
