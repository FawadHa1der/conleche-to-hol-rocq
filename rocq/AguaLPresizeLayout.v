(** A fresh zero table remains an empty, validly sized cons table after
    the actual presize header update; rejected sizes leave its eight slots. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState AguaLHeapWrites
  AguaLConsPresize AguaLPresizeWords.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState AguaLHeapWrites
  AguaLConsPresize AguaLPresizeWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPresizeLayout.
Definition consSlotCount m a := add (getD (W 0) (words m (tier0 a)) 0) (W 8).
Definition ConsHeaderLayout m a :=
  8<=U (consSlotCount m a) /\ U (consSlotCount m a) mod 8=0 /\
  2+2*U (consSlotCount m a)<=Z.of_nat (List.length (words m (tier0 a))).

Lemma getD_zero_store m a v : (0<List.length (words m a))%nat ->
  getD (W 0) (words (set64 m a (W 0) v) a) 0=v.
Proof.
  intro Nonempty; cbn [set64 words]; rewrite tierEq_self,presize_zero_unsigned.
  destruct (words m a); [cbn in Nonempty; lia|reflexivity].
Qed.
Lemma count_zero_header m a : getD (W 0) (words m (tier0 a)) 0=W 0 -> consSlotCount m a=W 8.
Proof. intro Zero; unfold consSlotCount; rewrite Zero; reflexivity. Qed.
Local Opaque W U evalBin len64.
Theorem presize_layout m a n :
  getD (W 0) (words m (tier0 a)) 0=W 0 ->
  18<=Z.of_nat (List.length (words m (tier0 a))) ->
  Z.of_nat (List.length (words m (tier0 a)))<2305843009213693952 ->
  ConsHeaderLayout (presizeMem m a n) a.
Proof.
  intros Zero Min Max; unfold presizeMem; destruct (presizeOK m a n) eqn:Ready.
  - assert (Gate:presizeGate m a n=true).
    { unfold presizeOK in Ready; apply andb_true_iff in Ready; exact (proj1 Ready). }
    destruct (presize_gate_layout m a n ltac:(unfold wordModulus; lia) Gate)
      as [Low [High [Aligned Room]]].
    unfold ConsHeaderLayout,consSlotCount.
    rewrite getD_zero_store by lia; rewrite presize_count by assumption.
    rewrite size_set64; repeat split; assumption.
  - unfold ConsHeaderLayout; rewrite count_zero_header by exact Zero.
    rewrite presize_eight_unsigned; repeat split; try reflexivity; lia.
Qed.
Print Assumptions presize_layout.
End AguaLPresizeLayout.
