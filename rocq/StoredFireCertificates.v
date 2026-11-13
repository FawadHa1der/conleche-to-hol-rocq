(** Full actual constructor firing certificates in the selected stored
    universe instance, for both plain and auxiliary rule comparands. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockHoleFacts FormerCheckFacts ConstructorGroupFacts OpenTyping OpenSyntaxFacts
  HoleMono SpineModel StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels
  StoredConstructorReading StoredConstructorRawFields SourceModelContext SourceModelExtension
  FittedSpine FittedParameterEquality SourceTelescopeExtension ContainerCtorLookup.
From ConLeche Require Import SourceTelescopeFrames SourceFrame SourceConstants SourceLevelSupport CertifiedTelescopeFields SourceComparisonValues.
From ConLeche Require Import StoredCertifiedPayload FrozenCaseThreeCerts DeclaredTelescopeFit PlainFireUniverse PlainFireParameters
  SourceClaims SourceIotaCertificates SourceSpines SourceConstructorResidual PlainCaseThreePayload IndexOpening IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module StoredFireCertificates.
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
  forall runmode recval mi rp rule us ctorUs args margs psi base ps,
  verifiedChecks runmode=true->
  IotaExecution.iotaCase3 next rule cv
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams cv)args rp))=true->
  IotaExecution.fireCheck runmode ops next dep recval mi rp rule cv us ctorUs args margs=ret true->
  length ctorUs=length(cv_lparams cv)->
  (forall n,In n(cv_lparams cv)->Level_substFn theta(cv_lparams cv)ctorUs n=psi n)->
  length gamma=dep->Sat nextval next theta gamma rho->Forall Good margs->
  length margs=np+nf->length ps=np->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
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
  intros c j cv np nf entry runmode recval mi rp rule us ctorUs args margs psi base ps
    verified case3 fire ctorArity agrees depth satisfied good count psCount parameters.
  destruct(StoredConstructorRawFields.checked C M H env cval datum clause signature syntax levels names
    c j cv np nf entry psi base ps psCount parameters)as[pds[body[raw[leaf[paramStrip[fieldStrip domains]]]]]].
  assert(arity:SpineModel.teleArity(length margs)(instantiateLevels(cv_lparams cv)ctorUs(cv_type cv))=true).
  { rewrite count;apply(PlainCaseThreePayload.strip_arity _ _ _ _
      (SourceConstructorResidual.strip_levels _ _ _ _ _ _ (IndexOpening.strip_append _ _ _ _ paramStrip _ _ _ fieldStrip))). }
  assert(bound:bvarBound(cv_type cv)=0).
  { pose proof(proj1(SourceFrame.bounded_spec _ 0)(StoredConstructorReading.bounded C M H datum env c j cv np nf entry));lia. }
  assert(closed:SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv)).
  { split;[exact(StoredConstructorReading.declared C M H datum env c j cv np nf entry)|split;
      [exact(StoredConstructorReading.closed C M H datum env c j cv np nf entry)|exact bound]]. }
  pose proof(StoredConstructorReading.lookup C M H datum env c j cv np nf entry)as lookup.
  pose proof(ContainerCtorLookup.found_name env _ _ lookup)as named;
    change(cv_name cv=StoredLfpDatum.constructorName datum c j)in named.
  assert(found:Env_find env(cv_name cv)=Some(CICtor cv np nf))by(rewrite named;exact lookup).
  destruct(FrozenCaseThreeCerts.stored env model next nextModel extension theta ops dep gamma rho infer equal
    runmode recval mi rp rule(cv_name cv)cv np nf us ctorUs args margs
    verified case3 fire found ctorArity closed depth satisfied good arity)
    as[residual[rest[residualRun[ctorFit[residualGood[residualDenoted[residualType[constructorDenoted constructorMember]]]]]]]].
  assert(fit:SpineModel.TeleFit cval env psi rho(cv_type cv)(map read margs)rest).
  { apply(proj1(DeclaredTelescopeFit.valuation env model(Level_substFn theta(cv_lparams cv)ctorUs)psi(cv_lparams cv)
      agrees _ (cv_type cv)rho rest(proj1 closed)));exact ctorFit. }
  assert(preparedReady:Forall Ready margs).
  { pose proof constructorDenoted as wd;rewrite SourceSpines.reading in wd.
    pose proof(proj1(proj2(SpineModel.wellDenoted_spine_inv nextval next theta _ _ _ wd)))as all.
    rewrite Forall_map in all;apply Forall_forall;intros a inside;split;
      [exact(proj1(Forall_forall _ _)good a inside)|exact(proj1(Forall_forall _ _)all a inside)]. }
  split;[exact constructorDenoted|split;[exact preparedReady|]].
  exists residual,rest;exact(conj residualRun(conj fit(conj residualGood(conj residualDenoted(conj residualType constructorMember))))).
Qed.
End Slots.
End StoredFireCertificates.
Print Assumptions StoredFireCertificates.checked.
