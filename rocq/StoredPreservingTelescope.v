(** The current instantiated former telescope has the same dependent
    products as its frozen stored reading at the preserving universe
    assignment. This transports each domain, including proof domains. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall HoleMono RecursiveHypothesis StoredLfpDatum StoredFormerSyntax StoredSyntaxDomains NestedFrozenLevels.
Unset Implicit Arguments.
Module StoredPreservingTelescope.
Import BlockInstallation.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem types:forall fs,
  Forall(fun e=>BlockInstallation.constsResolve(StoredLfpDatum.frozenEnv datum)e=true)fs->
  forall phi ks us rho leaf,
  RecursiveHypothesis.piArgs C M H cval env phi rho(map(instantiateLevels ks us)fs)leaf=
  RecursiveHypothesis.piArgs C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    (UniverseCompare.substFn phi ks us)rho fs leaf.
Proof.
  intros fs support;induction support as[|f fs supported rest ih];intros phi ks us rho leaf;[reflexivity|].
  cbn[map RecursiveHypothesis.piArgs].
  pose proof(NestedFrozenLevels.value(StoredLfpDatum.frozenEnv datum)(StoredLfpDatum.frozenValues datum)env cval
    (StoredFormerSyntax.frozen env cval datum syntax)(StoredFormerSyntax.levels env cval datum syntax)
    f supported phi ks us rho)as reading.
  unfold ST in reading;rewrite reading;apply piV_congr;intros x member;apply ih.
Qed.
Theorem indices:forall m,m<StoredLfpDatum.members datum->forall phi ks us rho leaf,
  let psi:=UniverseCompare.substFn phi ks us in
  RecursiveHypothesis.piArgs C M H cval env phi rho(map(instantiateLevels ks us)(StoredLfpDatum.indexFields datum m psi))leaf=
  RecursiveHypothesis.piArgs C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)
    psi rho(StoredLfpDatum.indexFields datum m psi)leaf.
Proof.
  intros m bound phi ks us rho leaf psi;apply types.
  pose proof(StoredSyntaxDomains.support env cval datum syntax m bound psi)as support.
  apply Forall_app in support;exact(proj2 support).
Qed.
End Reading.
End StoredPreservingTelescope.
Print Assumptions StoredPreservingTelescope.indices.
