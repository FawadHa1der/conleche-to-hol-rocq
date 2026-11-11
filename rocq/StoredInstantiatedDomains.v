(** N2 compares instantiated index domains in the current environment.
    Recorded raw support transports those comparisons back to the frozen
    datum at the actual substituted universe assignment, for every frame
    and every preceding value. No fit or proof-point injectivity is used. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall
  OpenSyntaxFacts StoredLfpDatum StoredFormerSyntax StoredSyntaxDomains SourceModelExtension
  SourceResolveSyntax ResolvedReading TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module StoredInstantiatedDomains.
Import BlockInstallation.
Lemma declared_telescope:forall fs tail ks,allLevelParamsDefined ks(InductiveBlocks.mkPis fs tail)=true->
  Forall(fun e=>allLevelParamsDefined ks e=true)fs.
Proof.
  induction fs as[|f fs ih];intros tail ks declared;[constructor|].
  cbn[InductiveBlocks.mkPis allLevelParamsDefined]in declared;apply andb_true_iff in declared as[head rest].
  constructor;[exact head|exact(ih tail ks rest)].
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem reading:forall m,m<StoredLfpDatum.members datum->forall cv caps,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->forall psi e,
  In e(StoredLfpDatum.ownParams datum m psi++StoredLfpDatum.indexFields datum m psi)->forall us,
  length us=length(cv_lparams cv)->forall phi rho,
  interp cval env phi rho(instantiateLevels(cv_lparams cv)us e)=
  interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    (Level_substFn phi(cv_lparams cv)us)rho e.
Proof.
  intros m bound cv caps found psi e member us arity phi rho.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[other[info[lookup[scoped[closed[declared[resolved shape]]]]]]].
  rewrite found in lookup;inversion lookup;subst other info.
  destruct(shape psi)as[s[equal level]];rewrite equal in declared.
  pose proof(proj1(Forall_forall _ _)(declared_telescope _ _ _ declared)e member)as e_declared.
  pose proof(proj1(Forall_forall _ _)(StoredSyntaxDomains.support env cval datum syntax m bound psi)e member)as e_resolved.
  rewrite(ResolvedReading.interp_resolved(StoredLfpDatum.frozenValues datum)cval(StoredLfpDatum.frozenEnv datum)env
    (SourceModelExtension.lookup _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax))
    (SourceModelExtension.values _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax))
    (instantiateLevels(cv_lparams cv)us e)ltac:(rewrite SourceResolveSyntax.levels;exact e_resolved)phi rho).
  rewrite(OpenSyntaxFacts.instantiateLevels_defined e(cv_lparams cv)us(eq_sym arity)e_declared).
  exact(interp_instL(StoredLfpDatum.frozenValues datum)(StoredFormerSyntax.levels env cval datum syntax)
    (StoredLfpDatum.frozenEnv datum)phi(cv_lparams cv)us e rho).
Qed.
Theorem comparison:forall fs ks us phi,
  (forall e,In e fs->forall rho,interp cval env phi rho(instantiateLevels ks us e)=
    interp(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)(Level_substFn phi ks us)rho e)->
  forall rho rho',TelescopeAgreement.Equal C M H cval env phi rho rho'(map(instantiateLevels ks us)fs)->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    (Level_substFn phi ks us)rho rho' fs.
Proof.
  induction fs as[|f fs ih];intros ks us phi values rho rho' agree;[exact I|].
  destruct agree as[head tail];split.
  - specialize(values f(or_introl eq_refl));rewrite values,values in head;exact head.
  - intro x;apply(ih ks us phi);[intros e member r;exact(values e(or_intror member)r)|exact(tail x)].
Qed.
Theorem indices:forall m,m<StoredLfpDatum.members datum->forall cv caps,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->forall us,
  length us=length(cv_lparams cv)->forall phi rho rho',
  TelescopeAgreement.Equal C M H cval env phi rho rho'
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.indexFields datum m(Level_substFn phi(cv_lparams cv)us)))->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    (Level_substFn phi(cv_lparams cv)us)rho rho'(StoredLfpDatum.indexFields datum m(Level_substFn phi(cv_lparams cv)us)).
Proof.
  intros m bound cv caps found us arity phi rho rho' agree;apply(comparison _ _ _ phi);[|exact agree].
  intros e member r;apply(reading m bound cv caps found(Level_substFn phi(cv_lparams cv)us)e);
    [apply in_app_iff;right;exact member|exact arity].
Qed.
End Reading.
End StoredInstantiatedDomains.
Print Assumptions StoredInstantiatedDomains.indices.
