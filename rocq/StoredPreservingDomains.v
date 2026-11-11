(** Frozen index domains at the source's preserving universe assignment.
    This is independent of any agreement on undeclared universe names:
    raw support and the exact instantiateLevels semantics suffice. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare BlockInstall
  StoredLfpDatum StoredFormerSyntax StoredSyntaxDomains NestedFrozenLevels TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module StoredPreservingDomains.
Import BlockInstallation.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem comparison:forall fs ks us phi,
  Forall(fun e=>constsResolve(StoredLfpDatum.frozenEnv datum)e=true)fs->forall rho rho',
  TelescopeAgreement.Equal C M H cval env phi rho rho'(map(instantiateLevels ks us)fs)->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    (UniverseCompare.substFn phi ks us)rho rho' fs.
Proof.
  induction fs as[|f fs IH];intros ks us phi support rho rho' agree;[exact I|].
  inversion support;subst;destruct agree as[head tail];split.
  - rewrite!(NestedFrozenLevels.value(StoredLfpDatum.frozenEnv datum)(StoredLfpDatum.frozenValues datum)env cval
      (StoredFormerSyntax.frozen env cval datum syntax)(StoredFormerSyntax.levels env cval datum syntax)f H2)in head;exact head.
  - intro x;apply(IH ks us phi);[assumption|exact(tail x)].
Qed.
Theorem indices:forall m,m<StoredLfpDatum.members datum->forall ks us phi rho rho',
  TelescopeAgreement.Equal C M H cval env phi rho rho'
    (map(instantiateLevels ks us)(StoredLfpDatum.indexFields datum m(UniverseCompare.substFn phi ks us)))->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    (UniverseCompare.substFn phi ks us)rho rho'(StoredLfpDatum.indexFields datum m(UniverseCompare.substFn phi ks us)).
Proof.
  intros m bound ks us phi rho rho' agree;apply(comparison _ ks us phi);[|exact agree].
  pose proof(StoredSyntaxDomains.support env cval datum syntax m bound(UniverseCompare.substFn phi ks us))as supported.
  apply Forall_app in supported;exact(proj2 supported).
Qed.
End Reading.
End StoredPreservingDomains.
Print Assumptions StoredPreservingDomains.indices.
