(** Raw support retained by a recorded former yields unconditional
    domain-value transport. The statement is valid even at ill-fitting
    preceding values, as required by the progressive N2 telescope law. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall StoredLfpDatum StoredFormerSyntax SourceModelExtension ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module StoredSyntaxDomains.
Import BlockInstallation.
Module D:=StoredLfpDatum.
Lemma telescope_support:forall fs tail env,constsResolve env(InductiveBlocks.mkPis fs tail)=true->
  Forall(fun e=>constsResolve env e=true)fs.
Proof.
  induction fs;intros tail env resolved;[constructor|].
  cbn[InductiveBlocks.mkPis constsResolve]in resolved;apply andb_true_iff in resolved as[head body].
  constructor;[exact head|exact(IHfs tail env body)].
Qed.
Section Domains.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:D.Data V).
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem support:forall m,m<D.members datum->forall psi,
  Forall(fun e=>constsResolve(D.frozenEnv datum)e=true)
    (D.ownParams datum m psi++D.indexFields datum m psi).
Proof.
  intros m bound psi;destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[cv[caps[lookup[scoped[closed[declared[resolved shape]]]]]]].
  destruct(shape psi)as[s[equal level]];rewrite equal in resolved;
    exact(telescope_support _ _ _ resolved).
Qed.
Theorem reading:forall m,m<D.members datum->forall psi e,
  In e(D.ownParams datum m psi++D.indexFields datum m psi)->forall phi rho,
  interp cval env phi rho e=interp(D.frozenValues datum)(D.frozenEnv datum)phi rho e.
Proof.
  intros m bound psi e member phi rho;apply(ResolvedReading.interp_resolved(D.frozenValues datum)cval(D.frozenEnv datum)env).
  - exact(SourceModelExtension.lookup _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax)).
  - exact(SourceModelExtension.values _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax)).
  - pose proof(support m bound psi)as all;rewrite Forall_forall in all;exact(all e member).
Qed.
End Domains.
End StoredSyntaxDomains.
Print Assumptions StoredSyntaxDomains.reading.
