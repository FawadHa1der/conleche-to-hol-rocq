(** Actual firing's level, parameter and full-spine checks establish
    the canonical stored payload, for both own and auxiliary rules. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockHoleFacts FormerCheckFacts ConstructorGroupFacts OpenTyping OpenSyntaxFacts
  HoleMono SpineModel StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels
  StoredConstructorReading StoredConstructorRawFields SourceModelContext SourceModelExtension
  FittedSpine FittedParameterEquality SourceTelescopeExtension ContainerCtorLookup.
From ConLeche Require Import SourceTelescopeFrames SourceFrame SourceConstants SourceLevelSupport CertifiedTelescopeFields SourceComparisonValues.
From ConLeche Require Import StoredCertifiedPayload FrozenCaseThreeCerts DeclaredTelescopeFit PlainFireUniverse PlainFireParameters
  SourceClaims SourceIotaCertificates SourceSpines SourceConstructorResidual PlainCaseThreePayload IndexOpening IotaExecution.
From ConLeche Require Import StoredFireCertificates SourceFireParameters.
Import ListNotations.
Unset Implicit Arguments.
Module StoredComparedFirePayload.
Import BlockInstallation BlockPositivity.
Section Slots.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Variables(next:Env)(nextModel:EnvModel next).
Hypothesis extension:SourceModelExtension.Holds env cval next(em_cval nextModel).
Variables(theta:Name->nat)(ops:CheckerOps)(dep:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation nextval:=(em_cval nextModel).
Local Abbreviation read:=(fun a=>interp nextval next theta rho(OpenTyping.readAt dep a)).
Local Abbreviation Ready:=(SourceComparisonValues.Ready next nextModel theta dep gamma rho).
Local Abbreviation Good:=(SourceIotaCertificates.Good next nextModel theta dep gamma rho).
Hypothesis infer:forall e T,opInfer ops next dep e=ret T->SourceClaims.Full next nextModel theta dep e T.
Hypothesis equal:forall a b,opDefEq ops next dep a b=ret true->SourceClaims.DefEq next nextModel theta dep a b.
Theorem checked:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall runmode recval mi rp rule us ctorUs args margs psi base,
  verifiedChecks runmode=true->rr_ctorParams rule=np->
  IotaExecution.iotaCase3 next rule cv
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams cv)args rp))=true->
  IotaExecution.fireCheck runmode ops next dep recval mi rp rule cv us ctorUs args margs=ret true->
  length ctorUs=length(cv_lparams cv)->
  (forall n,In n(cv_lparams cv)->Level_substFn theta(cv_lparams cv)ctorUs n=psi n)->
  length gamma=dep->Sat nextval next theta gamma rho->Forall Good margs->
  Forall Ready(snd(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams cv)args rp))->
  length margs=np+nf->
  let ps:=map read(snd(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams cv)args rp))in
  let fs:=skipn np(map read margs)in
  length ps=np->StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  map read margs=ps++fs /\
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))
    (StoredLfpDatum.fields datum psi c j)fs /\
  WellDenoted nextval next theta rho(OpenTyping.readAt dep(mkAppN(EConst(cv_name cv)ctorUs)margs)) /\
  Forall Ready margs /\
  exists residual rest,
    IotaExecution.piResidual(instantiateLevels(cv_lparams cv)ctorUs(cv_type cv))margs=Some residual /\
    SpineModel.TeleFit cval env psi rho(cv_type cv)(map read margs)rest /\
    Good residual /\WellDenoted nextval next theta rho(OpenTyping.readAt dep residual) /\
    IsTy(interp nextval next theta rho(OpenTyping.readAt dep residual)) /\
    P.mem C(interp nextval next theta rho(OpenTyping.readAt dep(mkAppN(EConst(cv_name cv)ctorUs)margs)))
      (interp nextval next theta rho(OpenTyping.readAt dep residual)).
Proof.
  intros c j cv np nf entry runmode recval mi rp rule us ctorUs args margs psi base
    verified ruleParams case3 fire ctorArity agrees depth satisfied good expected count ps fs psCount parameters.
  destruct(StoredFireCertificates.checked C M H env model datum clause signature syntax levels names
    next nextModel extension theta ops dep gamma rho infer equal c j cv np nf entry
    runmode recval mi rp rule us ctorUs args margs psi base ps verified case3 fire ctorArity agrees
    depth satisfied good count psCount parameters)as[constructorDenoted[preparedReady[residual[rest[residualRun[fit tail]]]]]].
  pose proof(SourceFireParameters.compared next nextModel theta ops dep gamma rho equal
    runmode recval mi rp rule cv us ctorUs args margs verified case3 fire satisfied preparedReady expected)as compared.
  rewrite ruleParams in compared;fold ps in compared.
  assert(argsCount:length(firstn np(map read margs))=np)by(rewrite length_firstn,length_map,count;apply Nat.min_l;lia).
  assert(fieldCount:length fs=nf)by(unfold fs;rewrite length_skipn,length_map,count;lia).
  destruct(StoredCertifiedPayload.fields C M H env model datum clause signature syntax levels names c j cv np nf entry
    psi base ps(firstn np(map read margs))fs rho rest psCount argsCount fieldCount parameters
    ltac:(unfold fs;rewrite firstn_skipn;exact fit)compared)as[same[fields result]].
  split;[rewrite <-same;unfold fs;apply eq_sym,firstn_skipn|split;[exact fields|split;[exact constructorDenoted|split;[exact preparedReady|]]]].
  exists residual,rest;exact(conj residualRun(conj fit tail)).
Qed.
End Slots.
End StoredComparedFirePayload.
Print Assumptions StoredComparedFirePayload.checked.
