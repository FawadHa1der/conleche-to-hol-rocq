(** The stored list of member holes is exactly the indexed operator's
    reverse-indexed frame. Equality is pointwise; functional extensionality
    is used only by callers that explicitly carry that metatheory. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono HoleFrame SatisfiedSpine.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexedFrame.
Lemma sequence:forall V(k:nat)(f rho:nat->V)i,
  HoleMonotonicity.consList(map f(seq 0 k))rho i=
    if i<?k then f(k-1-i)else rho(i-k).
Proof.
  intros V k;induction k as[|k ih];intros f rho i.
  - cbn[seq map HoleMonotonicity.consList];rewrite Nat.sub_0_r;reflexivity.
  - rewrite seq_S,map_app,SatisfiedSpine.consList_append;cbn[map HoleMonotonicity.consList].
    rewrite Nat.add_0_l;destruct i as[|i];cbn[push].
    + replace(0<?S k)with true by(symmetry;apply Nat.ltb_lt;lia).
      cbn;f_equal;lia.
    + rewrite ih;change((if i<?k then f(k-1-i)else rho(i-k))=
        if i<?k then f(S k-1-S i)else rho(S i-S k)).
      destruct(i<?k);f_equal;lia.
Qed.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Theorem member:forall cval env psi k u ids rho X i,
  HoleMonotonicity.consList(map(MemberHoleFrames.holeVal C M H cval env psi u ids rho X)(seq 0 k))rho i=
    MemberHoleFrames.frame C M H cval env psi k u ids rho X i.
Proof. intros;exact(sequence V k _ rho i). Qed.
End Frame.
End StoredIndexedFrame.
Print Assumptions StoredIndexedFrame.member.
