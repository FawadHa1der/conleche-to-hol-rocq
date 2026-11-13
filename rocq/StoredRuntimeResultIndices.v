(** Executed constructor residual indices agree with the frozen stored
    index expressions using the actual certificate and declared support. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockHoleFacts FormerCheckFacts ConstructorGroupFacts OpenTyping OpenSyntaxFacts
  HoleMono SpineModel StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels
  StoredConstructorReading StoredConstructorRawFields SourceModelContext SourceModelExtension
  FittedSpine FittedParameterEquality SourceTelescopeExtension ContainerCtorLookup.
From ConLeche Require Import SourceTelescopeFrames SourceFrame SourceConstants SourceLevelSupport CertifiedTelescopeFields SourceComparisonValues.
From ConLeche Require Import StoredConstructorRawResults SourceFrozenResultIndices FlatPosMono FlatFieldTelescope
  ParameterReading ParameterResultReading DeclaredCrestReading CtorReturn IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRuntimeResultIndices.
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
Theorem reading:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall raw leaf name us,InductiveBlocks.stripPis(np+nf)(cv_type cv)=Some(raw,leaf)->getAppFn leaf=EConst name us->
  forall psi base ps,length ps=np->StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  forall theta ctorUs margs residual dep rho fs rest,
  length ctorUs=length(cv_lparams cv)->length margs=np+nf->length fs=nf->
  (forall n,In n(cv_lparams cv)->Level_substFn theta(cv_lparams cv)ctorUs n=psi n)->
  (forall a,In a margs->FlatPositivityMono.Scoped dep a)->
  IotaExecution.piResidual(instantiateLevels(cv_lparams cv)ctorUs(cv_type cv))margs=Some residual->
  map(fun a=>interp(em_cval nextModel)next theta rho(OpenTyping.readAt dep a))margs=ps++fs->
  SpineModel.TeleFit cval env psi rho(cv_type cv)(ps++fs)rest->
  map(interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList fs(StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))))
    (StoredLfpDatum.resultIndices datum psi c j)=
  map(fun a=>interp(em_cval nextModel)next theta rho(OpenTyping.readAt dep a))(skipn np(getAppArgs residual)).
Proof.
  intros c j cv np nf entry raw leaf name us strip head psi base ps count satisfied
    theta ctorUs margs residual dep rho fs rest arity argCount fieldCount agree scoped run values fit.
  etransitivity;[symmetry;exact(StoredConstructorRawResults.checked C M H env cval datum clause signature syntax levels names
    c j cv np nf entry raw leaf name us strip head psi base ps count satisfied fs fieldCount)|].
  assert(free:hasFvar(cv_type cv)=false)by(exact(StoredConstructorReading.closed C M H datum env c j cv np nf entry)).
  assert(bound:bvarBound(cv_type cv)=0).
  { pose proof(proj1(SourceFrame.bounded_spec _ 0)(StoredConstructorReading.bounded C M H datum env c j cv np nf entry));lia. }
  assert(declared:allLevelParamsDefined(cv_lparams cv)(cv_type cv)=true)
    by(exact(StoredConstructorReading.declared C M H datum env c j cv np nf entry)).
  pose proof(StoredConstructorReading.lookup C M H datum env c j cv np nf entry)as lookup.
  pose proof(proj1(SourceLevelSupport.raw_type env model _ _ lookup(conj declared(conj free bound))psi rho))as denoted.
  pose proof(SourceFrozenResultIndices.reading env model next nextModel extension theta psi(cv_lparams cv)ctorUs
    (cv_type cv)margs raw leaf residual dep name us np rho
    scoped free bound declared arity agree ltac:(rewrite argCount;exact strip)head run denoted rest
    ltac:(rewrite values;exact fit))as same.
  symmetry;etransitivity;[exact same|];rewrite values.
  apply map_ext_in;intros a inside.
  assert(freeRange:fvarRange(cv_type cv)=0).
  { pose proof(SourceFrame.wscoped_range _ 0(SourceConstants.closed_scoped _ 0 free));lia. }
  destruct(ParameterTelescopeReading.stripPis_bounds(np+nf)(cv_type cv)raw leaf strip 0 0
    ltac:(lia)ltac:(lia))as[leafFree leafBound].
  assert(argument:In a(getAppArgs leaf)).
  { rewrite <-(firstn_skipn np(getAppArgs leaf));apply in_or_app;right;exact inside. }
  pose proof(proj2(ParameterResultReading.args_bounds leaf 0(np+nf)leafFree ltac:(lia)a argument))as limited.
  apply(DeclaredConstructorReading.interp_range_ext cval env psi a(np+nf)limited).
  intros i low;change(HoleMonotonicity.consList(ps++fs)rho i=
    HoleMonotonicity.consList fs(HoleMonotonicity.consList ps base)i).
  rewrite FlatFieldTelescope.consList_append;apply ConstructorReturnReading.consList_low.
  rewrite length_app,count,fieldCount;lia.
Qed.
End Slots.
End StoredRuntimeResultIndices.
Print Assumptions StoredRuntimeResultIndices.reading.
