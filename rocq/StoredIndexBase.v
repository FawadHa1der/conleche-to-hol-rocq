(** A stored member's raw closed telescope bounds every index domain by
    its actual parameter prefix. Its index set ignores the lower frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts
  StoredLfpDatum StoredFormerSyntax StoredContainerLeaf BoundedTelescopeFrames HoleMono CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexBase.
Section Indices.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem bounded:forall m,m<StoredLfpDatum.members datum->forall psi,
  BoundedTelescopeFrames.Bounded(length(StoredLfpDatum.params datum psi))(StoredLfpDatum.indexFields datum m psi).
Proof.
  intros m bound psi;destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[cv[caps[found[rawBound[closed[declared[resolved shape]]]]]]].
  destruct(shape psi)as[s[equal level]].
  rewrite equal,StoredContainerLeaf.mkPis_append in rawBound.
  pose proof(proj2(BoundedTelescopeFrames.pis _ _ _ rawBound))as tail.
  cbn[Nat.add]in tail.
  rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound psi)in tail.
  exact(proj1(BoundedTelescopeFrames.pis _ _ _ tail)).
Qed.
Theorem indices:forall m psi ps rho rho',m<StoredLfpDatum.members datum->
  length ps=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps rho)m=
    StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps rho')m.
Proof.
  intros m psi ps rho rho' bound count;apply(BoundedTelescopeFrames.tower C M H
    (StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi _ _ (bounded m bound psi)).
  intros i inside;apply ConstructorReturnReading.consList_low;lia.
Qed.
End Indices.
End StoredIndexBase.
Print Assumptions StoredIndexBase.indices.
