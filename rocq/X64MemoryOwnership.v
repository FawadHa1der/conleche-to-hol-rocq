(** Memory ownership is a property of individual bytes. A concrete store
    preserves the ownership needed by every later read, even for overlapping
    reads and stores; only the contents may change. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames.
Import X64Words X64 X64Memory X64MemoryFrames.
Set Implicit Arguments.
Module X64MemoryOwnership.
Definition Owned (m : memory) (a : word) := exists b,m a=Some b.
Definition PreservesOwnership (m m' : memory) := forall a,Owned m a -> Owned m' a.
Theorem load_owned n m a : (exists v,load n m a=Some v) <->
  forall i,(i<n)%nat -> Owned m (offset a i).
Proof.
  revert a. induction n as [|n IH]; intro a.
  - split; [intros _ i I; lia|intros _; exists 0%Z; reflexivity].
  - split.
    + intros [v H] i I. cbn [load] in H.
      destruct (m a) as [b|] eqn:B; [|discriminate].
      destruct (load n m (add a (W 1))) as [z|] eqn:L; [|discriminate].
      destruct i as [|i].
      * rewrite offset_zero; exists b; exact B.
      * rewrite <-offset_next; apply (proj1 (IH _) (ex_intro _ z L)); lia.
    + intro H. destruct (H 0%nat ltac:(lia)) as [b B]. rewrite offset_zero in B.
      assert (T : exists z,load n m (add a (W 1))=Some z).
      { apply (proj2 (IH _)); intros i I; rewrite offset_next; apply H; lia. }
      destruct T as [z L]. exists (UB b+256*z)%Z. cbn [load]; now rewrite B,L.
Qed.
Lemma ownership_refl m : PreservesOwnership m m.
Proof. intros a H; exact H. Qed.
Lemma ownership_trans m m' m'' : PreservesOwnership m m' -> PreservesOwnership m' m'' ->
  PreservesOwnership m m''.
Proof. intros A B a H; apply B,A,H. Qed.
Theorem store_ownership n m a v : PreservesOwnership m (store n m a v).
Proof. intros q [b H]; eapply store_preserves_owned; exact H. Qed.
Theorem ownership_load n m m' a : PreservesOwnership m m' ->
  (exists v,load n m a=Some v) -> exists v,load n m' a=Some v.
Proof. intros O H; apply load_owned; intros i I; apply O; eapply load_owned; eauto. Qed.
Theorem store_preserves_load_ownership n k m a b v old :
  load n m a=Some old -> exists new,load n (store k m b v) a=Some new.
Proof. intro H; eapply ownership_load; [apply store_ownership|eauto]. Qed.
Print Assumptions store_preserves_load_ownership.
End X64MemoryOwnership.
