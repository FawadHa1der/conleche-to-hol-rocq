(** Empty persistent cons tables stay empty across presizing.  This is the
    precise slot/header memory invariant, not yet the complete arena relation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLConsPresize AguaLPresizeTables
  AguaLPresizeFrame AguaLPresizeWords AguaLPresizeLayout.
Import ListNotations X64Words AguaL AguaLBceState AguaLConsPresize AguaLPresizeTables
  AguaLPresizeFrame AguaLPresizeWords AguaLPresizeLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPresizeEmpty.
Definition EmptyConsMemory m a := ConsHeaderLayout m a /\
  forall i,i<>0 -> getD (W 0) (words m (tier0 a)) i=W 0.
Lemma presize_words_other m a n b : b<>tier0 a -> words (presizeMem m a n) b=words m b.
Proof.
  intro Other; apply (@header_other [tier0 a] m (presizeMem m a n)
    (@presize_header_frame [tier0 a] m a n (or_introl eq_refl)) b).
  simpl; intros [Eq|No]; [apply Other; symmetry; exact Eq|contradiction].
Qed.
Lemma presize_words_size m a n b : List.length (words (presizeMem m a n) b)=List.length (words m b).
Proof. exact (@header_sizes [tier0 a] m (presizeMem m a n) (@presize_header_frame [tier0 a] m a n (or_introl eq_refl)) b). Qed.
Local Opaque U W len64.
Lemma presize_layout_preserved m a n : ConsHeaderLayout m a ->
  Z.of_nat (List.length (words m (tier0 a)))<wordModulus ->
  ConsHeaderLayout (presizeMem m a n) a.
Proof.
  intros Layout Fit; unfold presizeMem; destruct (presizeOK m a n) eqn:Ready; [|exact Layout].
  assert (Gate:presizeGate m a n=true).
  { unfold presizeOK in Ready; apply andb_true_iff in Ready; exact (proj1 Ready). }
  destruct (presize_gate_layout m a n Fit Gate) as [Low [High [Aligned Room]]].
  unfold ConsHeaderLayout,consSlotCount.
  rewrite getD_zero_store by lia; rewrite presize_count by assumption.
  rewrite size_set64; repeat split; assumption.
Qed.
Theorem presize_empty_preserved m a n b : EmptyConsMemory m b ->
  Z.of_nat (List.length (words m (tier0 b)))<wordModulus ->
  EmptyConsMemory (presizeMem m a n) b.
Proof.
  intros [Layout Zero] Fit; split.
  - destruct (Nat.eq_dec a b) as [Same|Other].
    + subst b; apply presize_layout_preserved; assumption.
    + unfold ConsHeaderLayout,consSlotCount in *; rewrite presize_words_other; [exact Layout|].
      intro Eq; apply Other; symmetry; exact (f_equal arr Eq).
  - intros i Nonzero; unfold getD.
    rewrite (@header_nonzero [tier0 a] m (presizeMem m a n)
      (@presize_header_frame [tier0 a] m a n (or_introl eq_refl)) (tier0 b) i Nonzero).
    apply Zero,Nonzero.
Qed.
Theorem presize_tables_empty_preserved m input app lam all b : EmptyConsMemory m b ->
  Z.of_nat (List.length (words m (tier0 b)))<wordModulus ->
  EmptyConsMemory (presizeTablesMem m input app lam all) b.
Proof.
  intros Empty Fit; unfold presizeTablesMem.
  apply presize_empty_preserved; [|rewrite !presize_words_size; exact Fit].
  apply presize_empty_preserved; [|rewrite presize_words_size; exact Fit].
  apply presize_empty_preserved; assumption.
Qed.
Print Assumptions presize_tables_empty_preserved.
End AguaLPresizeEmpty.
