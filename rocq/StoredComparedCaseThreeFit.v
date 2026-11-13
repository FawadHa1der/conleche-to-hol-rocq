(** Full source comparison and telescope certificates build the canonical
    selected payload, its exact result index and future constructor value. *)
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
From ConLeche Require Import StoredComparedFirePayload StoredRuntimeResultIndices StoredCaseThreeIndex
  StoredIndexVectorFit StoredRuntimeConstructorApplication SourceFramedReading FlatPosMono TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module StoredComparedCaseThreeFit.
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
  c<StoredLfpDatum.members datum->j<StoredLfpDatum.constructorCount datum c->
  forall raw leaf name levels,InductiveBlocks.stripPis(np+nf)(cv_type cv)=Some(raw,leaf)->getAppFn leaf=EConst name levels->
  forall runmode recval mi rp rule us ctorUs args margs psi base,
  verifiedChecks runmode=true->rr_ctorParams rule=np->
  IotaExecution.iotaCase3 next rule cv
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams cv)args rp))=true->
  IotaExecution.fireCheck runmode ops next dep recval mi rp rule cv us ctorUs args margs=ret true->
  length ctorUs=length(cv_lparams cv)->
  (forall n,In n(cv_lparams cv)->Level_substFn theta(cv_lparams cv)ctorUs n=psi n)->
  length gamma=dep->Sat nextval next theta gamma rho->Forall Ready args->Forall Good margs->
  Forall Ready(snd(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams cv)args rp))->
  mi<=length args->length margs=np+nf->
  let ps:=map read(snd(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams cv)args rp))in
  let fs:=skipn np(map read margs)in
  let is:=map read(skipn rp(firstn mi args))in
  length ps=np->StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList ps base)(StoredLfpDatum.indexFields datum c psi)is->
  StoredLfpDatum.Fits C M H datum psi(HoleMonotonicity.consList ps base)
    (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base))
    (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum c psi)is)c j fs /\
  WellDenoted nextval next theta rho(OpenTyping.readAt dep(mkAppN(EConst(cv_name cv)ctorUs)margs)) /\
  interp nextval next theta rho(OpenTyping.readAt dep(mkAppN(EConst(cv_name cv)ctorUs)margs))=
    StoredLfpDatum.injection datum psi c j fs.
Proof.
  intros c j cv np nf entry bounded jb raw leaf name rawLevels strip head runmode recval mi rp rule us ctorUs args margs psi base
    verified ruleParams case3 fire ctorArity agrees depth satisfied ready good expected enough count ps fs is psCount parameters indexFit.
  destruct(StoredComparedFirePayload.checked C M H env model datum clause signature syntax levels names
    next nextModel extension theta ops dep gamma rho infer equal c j cv np nf entry
    runmode recval mi rp rule us ctorUs args margs psi base verified ruleParams case3 fire ctorArity agrees
    depth satisfied good expected count psCount parameters)
    as[values[payload[denoted[preparedReady[residual[rest[residualRun[tele[residualGood[residualDenoted[residualType residualMember]]]]]]]]]]].
  change(map read margs=ps++fs)in values.
  change(SpineModel.TeleFit cval env psi rho(cv_type cv)(map read margs)rest)in tele.
  assert(fsCount:length fs=nf)by(unfold fs;rewrite length_skipn,length_map,count;lia).
  assert(scoped:forall a,In a margs->FlatPositivityMono.Scoped dep a).
  { intros a inside;exact(SourceFramedReading.scope _ _(proj1(proj1(Forall_forall _ _)good a inside))). }
  pose proof(StoredRuntimeResultIndices.reading C M H env model datum clause signature syntax levels names next nextModel extension
    c j cv np nf entry raw leaf name rawLevels strip head psi base ps psCount parameters
    theta ctorUs margs residual dep rho fs rest ctorArity count fsCount agrees scoped residualRun values
    ltac:(rewrite values in tele;exact tele))as retained.
  assert(width:c<StoredLfpDatum.width datum)
    by(exact(Nat.lt_le_trans _ _ _ bounded(StoredLfpDatum.members_first C M H datum cval clause))).
  pose proof(StoredCaseThreeIndex.checked C M H datum cval clause next nextModel theta ops dep gamma rho equal
    psi(HoleMonotonicity.consList ps base)c j fs parameters width jb payload
    runmode recval mi rp rule cv us ctorUs args margs residual np verified ruleParams enough case3 fire residualRun
    satisfied(conj residualGood residualDenoted)ready retained indexFit)as indexValues.
  pose proof(StoredIndexVectorFit.checked C M H datum cval clause psi(HoleMonotonicity.consList ps base)parameters
    c j fs is width jb payload indexFit indexValues)as fitted.
  split;[exact fitted|split;[exact denoted|]].
  exact(StoredRuntimeConstructorApplication.checked C M H env model datum clause signature syntax levels names next nextModel extension
    c j cv np nf entry bounded jb psi base ps fs psCount parameters payload theta ctorUs rho dep margs agrees values).
Qed.
End Slots.
End StoredComparedCaseThreeFit.
Print Assumptions StoredComparedCaseThreeFit.checked.
