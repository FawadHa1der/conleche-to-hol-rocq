(** Executed argument checks at a stored former's raw parameter domains
    give the recorded common parameter satisfaction. The domains are
    transported individually using retained syntax and frozen support. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall
  HoleMono StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredInstantiatedDomains
  StoredContainerLeaf FittedContext StoredSyntaxDomains NestedFrozenLevels LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module StoredParameterFit.
Import BlockInstallation.
Section Domains.
Context{V:Type}{ST:SetTheory V}.
Variables(cval values:Name->(Name->nat)->V)(env frozen:Env)(phi psi:Name->nat)(change:Expr->Expr).
Theorem transport:forall fs,
  (forall e,In e fs->forall rho,interp cval env phi rho(change e)=interp values frozen psi rho e)->
  forall rho xs,HoleMonotonicity.SpineFit cval env phi rho(map change fs)xs->
    HoleMonotonicity.SpineFit values frozen psi rho fs xs.
Proof.
  induction fs as[|f fs ih];intros equal rho[|x xs]fitted;try contradiction;[exact I|].
  cbn[map HoleMonotonicity.SpineFit]in fitted|-*;destruct fitted as[head tail];split.
  - rewrite <-(equal f(or_introl eq_refl)rho);exact head.
  - apply ih;[intros e member r;exact(equal e(or_intror member)r)|exact tail].
Qed.
End Domains.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Lemma own_fitted:forall m psi rho xs,m<StoredLfpDatum.members datum->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    psi rho(StoredLfpDatum.ownParams datum m psi)xs->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList xs rho).
Proof.
  intros m psi rho xs bound own;destruct(signature m bound psi rho)as[tail[denoted member]].
  rewrite StoredContainerLeaf.mkPis_append in denoted.
  apply(StoredLfpDatum.parameter_sat_inv C M H datum cval clause m bound psi).
  exact(FittedContext.closed(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    _ _ _ _(StoredContainerLeaf.strip_prefix(StoredLfpDatum.ownParams datum m psi)
      (InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum m psi)tail))rho xs denoted own).
Qed.
Theorem specialized:forall m cv caps us phi rho xs,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  length us=length(cv_lparams cv)->
  let psi:=Level_substFn phi(cv_lparams cv)us in
  HoleMonotonicity.SpineFit cval env phi rho
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.ownParams datum m psi))xs->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList xs rho).
Proof.
  intros m cv caps us phi rho xs bound found arity psi fitted.
  assert(own:HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    psi rho(StoredLfpDatum.ownParams datum m psi)xs).
  { apply(transport cval(StoredLfpDatum.frozenValues datum)env(StoredLfpDatum.frozenEnv datum)phi psi
      (instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.ownParams datum m psi));[|exact fitted].
    intros e member r;exact(StoredInstantiatedDomains.reading C M H env cval datum syntax m bound cv caps found
      psi e ltac:(apply in_app_iff;left;exact member)us arity phi r). }
  exact(own_fitted m psi rho xs bound own).
Qed.
Theorem preserving:forall m cv caps us phi rho xs,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  HoleMonotonicity.SpineFit cval env phi rho
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.ownParams datum m psi))xs->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList xs rho).
Proof.
  intros m cv caps us phi rho xs bound found psi fitted;apply(own_fitted m psi rho xs bound).
  apply(NestedFrozenLevels.fits(StoredLfpDatum.frozenEnv datum)(StoredLfpDatum.frozenValues datum)env cval
    (StoredFormerSyntax.frozen env cval datum syntax)(StoredFormerSyntax.levels env cval datum syntax)
    (StoredLfpDatum.ownParams datum m psi));[|exact fitted].
  pose proof(StoredSyntaxDomains.support env cval datum syntax m bound psi)as support.
  apply Forall_app in support;exact(proj1 support).
Qed.
End Parameters.
End StoredParameterFit.
Print Assumptions StoredParameterFit.specialized.
