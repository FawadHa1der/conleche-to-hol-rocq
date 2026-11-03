(** Separation facts for actual compiler word-array/frame stores. These are
    derived from byte-memory operations, including wrapping addresses. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory.
Import X64Words X64 X64Memory.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64MemoryFrames.
Lemma offset_add a i j : offset (offset a i) j = offset a (i+j).
Proof.
  unfold offset. rewrite U_W,W_add_mod,Nat2Z.inj_add. f_equal; ring.
Qed.
Lemma load_ext n m m' a :
  (forall i, (i<n)%nat -> m (offset a i) = m' (offset a i)) -> load n m a = load n m' a.
Proof.
  revert a. induction n as [|n IH]; intros a H; [reflexivity|].
  assert (H0 : m a = m' a) by (specialize (H 0%nat ltac:(lia)); now rewrite offset_zero in H).
  change ((match m a,load n m (add a (W 1)) with
    | Some b,Some v=>Some (UB b+256*v) | _,_=>None end) =
    (match m' a,load n m' (add a (W 1)) with
    | Some b,Some v=>Some (UB b+256*v) | _,_=>None end)).
  rewrite H0,IH; [reflexivity|]. intros i I. rewrite offset_next; apply H; lia.
Qed.
Definition DisjointWords a b := forall i j, (i<8)%nat -> (j<8)%nat -> offset a i <> offset b j.
Lemma disjoint_words_sym a b : DisjointWords a b -> DisjointWords b a.
Proof. intros H i j I J E; apply (H j i J I); symmetry; exact E. Qed.
Theorem store_preserves_disjoint_word m a b v : DisjointWords a b ->
  load 8 (store 8 m a (U v)) b = load 8 m b.
Proof.
  intro D; apply load_ext. intros j J; apply store_word_frame.
  intros i I E; apply (D i j I J); symmetry; exact E.
Qed.
Theorem array_words_disjoint base i j :
  8*Z.of_nat (Datatypes.S i) <= wordModulus ->
  8*Z.of_nat (Datatypes.S j) <= wordModulus -> i<>j ->
  DisjointWords (offset base (8*i)) (offset base (8*j)).
Proof.
  intros I J N x y X Y E. rewrite !offset_add in E.
  assert (Z.of_nat (8*i+x) < wordModulus) as Xb by (rewrite Nat2Z.inj_add,Nat2Z.inj_mul; lia).
  assert (Z.of_nat (8*j+y) < wordModulus) as Yb by (rewrite Nat2Z.inj_add,Nat2Z.inj_mul; lia).
  apply offset_injective in E; try assumption. lia.
Qed.
Theorem store_preserves_other_array_word m base i j v :
  8*Z.of_nat (Datatypes.S i) <= wordModulus ->
  8*Z.of_nat (Datatypes.S j) <= wordModulus -> i<>j ->
  load 8 (store 8 m (offset base (8*i)) (U v)) (offset base (8*j)) =
  load 8 m (offset base (8*j)).
Proof. intros; apply store_preserves_disjoint_word; apply array_words_disjoint; assumption. Qed.
Lemma putByte_preserves_owned m a b q old : m q = Some old -> exists value, putByte m a b q = Some value.
Proof.
  intro H; unfold putByte; destruct (eqb q a); [exists b|exists old]; auto.
Qed.
Theorem store_preserves_owned n m a v q old : m q = Some old -> exists value, store n m a v q = Some value.
Proof.
  revert m a v old. induction n as [|n IH]; intros m a v old H; [eauto|].
  destruct (@putByte_preserves_owned m a (B v) q old H) as [b E].
  apply (IH (putByte m a (B v)) (add a (W 1)) (v/256) b E).
Qed.
Print Assumptions store_preserves_other_array_word.
End X64MemoryFrames.
