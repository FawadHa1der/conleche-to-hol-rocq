(** Executed plain firing certificates supply stored field fits, exact
    semantic parameters and actual constructor denotation in future models. *)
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
Module StoredPlainFirePayload.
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
  forall runmode recval mi rp rule us ctorUs args margs base,
  verifiedChecks runmode=true->rr_fire rule=FirePlain->rr_ctorParams rule=np->
  IotaExecution.iotaCase3 next rule cv
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams cv)args rp))=true->
  IotaExecution.fireCheck runmode ops next dep recval mi rp rule cv us ctorUs args margs=ret true->
  length ctorUs=length(cv_lparams cv)->length us=length(cv_lparams recval)->
  (forall n,In n(cv_lparams cv)->In n(cv_lparams recval))->
  length gamma=dep->Sat nextval next theta gamma rho->Forall Ready args->Forall Good margs->
  length margs=np+nf->np<=length args->
  let phi:=Level_substFn theta(cv_lparams recval)us in
  let ps:=firstn np(map read args)in
  let fs:=skipn np(map read margs)in
  StoredLfpDatum.ParameterSat C M H datum phi(HoleMonotonicity.consList ps base)->
  map read margs=ps++fs /\
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)phi
    (StoredLfpDatum.frame C M H datum phi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum phi(HoleMonotonicity.consList ps base)))
    (StoredLfpDatum.fields datum phi c j)fs /\
  WellDenoted nextval next theta rho(OpenTyping.readAt dep(mkAppN(EConst(cv_name cv)ctorUs)margs)) /\
  Forall Ready margs /\
  exists residual rest,
    IotaExecution.piResidual(instantiateLevels(cv_lparams cv)ctorUs(cv_type cv))margs=Some residual /\
    SpineModel.TeleFit cval env phi rho(cv_type cv)(map read margs)rest /\
    Good residual /\WellDenoted nextval next theta rho(OpenTyping.readAt dep residual) /\
    IsTy(interp nextval next theta rho(OpenTyping.readAt dep residual)) /\
    P.mem C(interp nextval next theta rho(OpenTyping.readAt dep(mkAppN(EConst(cv_name cv)ctorUs)margs)))
      (interp nextval next theta rho(OpenTyping.readAt dep residual)).
Proof.
  intros c j cv np nf entry runmode recval mi rp rule us ctorUs args margs base
    verified plain ruleParams case3 fire ctorArity recArity includes depth satisfied ready good count enough phi ps fs parameters.
  assert(psCount:length ps=np)by(unfold ps;rewrite length_firstn,length_map,Nat.min_l;[reflexivity|exact enough]).
  assert(argsCount:length(firstn np(map read margs))=np)by(rewrite length_firstn,length_map,count;apply Nat.min_l;lia).
  assert(fieldCount:length fs=nf)by(unfold fs;rewrite length_skipn,length_map,count;lia).
  destruct(StoredConstructorRawFields.checked C M H env cval datum clause signature syntax levels names
    c j cv np nf entry phi base ps psCount parameters)as[pds[body[raw[leaf[paramStrip[fieldStrip domains]]]]]].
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
  assert(fit:SpineModel.TeleFit cval env phi rho(cv_type cv)(map read margs)rest).
  { apply(proj1(DeclaredTelescopeFit.valuation env model(Level_substFn theta(cv_lparams cv)ctorUs)phi(cv_lparams cv)
      (PlainFireUniverse.plain runmode ops next dep recval mi rp rule cv us ctorUs args margs
        verified plain case3 fire recArity includes theta)_ (cv_type cv)rho rest(proj1 closed)));exact ctorFit. }
  assert(preparedReady:Forall Ready margs).
  { pose proof constructorDenoted as wd;rewrite SourceSpines.reading in wd.
    pose proof(proj1(proj2(SpineModel.wellDenoted_spine_inv nextval next theta _ _ _ wd)))as all.
    rewrite Forall_map in all;apply Forall_forall;intros a inside;split;
      [exact(proj1(Forall_forall _ _)good a inside)|exact(proj1(Forall_forall _ _)all a inside)]. }
  pose proof(PlainFireParameters.compared next nextModel theta ops dep gamma rho equal
    runmode recval mi rp rule cv us ctorUs args margs np verified plain ruleParams case3 fire satisfied ready preparedReady)as compared.
  destruct(StoredCertifiedPayload.fields C M H env model datum clause signature syntax levels names c j cv np nf entry
    phi base ps(firstn np(map read margs))fs rho rest psCount argsCount fieldCount parameters
    ltac:(unfold fs;rewrite firstn_skipn;exact fit)compared)as[same[fields result]].
  split;[rewrite <-same;unfold fs;apply eq_sym,firstn_skipn|split;[exact fields|split;[exact constructorDenoted|split;[exact preparedReady|]]]].
  exists residual,rest;exact(conj residualRun(conj fit(conj residualGood(conj residualDenoted(conj residualType constructorMember))))).
Qed.
End Slots.
End StoredPlainFirePayload.
Print Assumptions StoredPlainFirePayload.checked.
