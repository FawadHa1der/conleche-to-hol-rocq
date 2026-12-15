(** The pending stack depth lives in low-tier control word 130. Preserve its
    unsigned bound on successful reads, including heaps too short for a read. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArrayWrites
  AguaLBceFacts AguaLArenaMemory AguaLProtectedControlIndex AguaLAbiInitialHeap.
Import X64Words X64CompilerBin AguaL AguaLArrayWrites AguaLBceFacts
  AguaLArenaMemory AguaLProtectedControlIndex AguaLAbiInitialHeap.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingCell.

(** The inclusive upper bound used by ConAgua/Arena/DeclBase.lean, PendR.bound. *)
Definition pendingLimit : Z := 4611686018427387904.
Lemma marker_room n : U n <= pendingLimit -> U n < halfModulus.
Proof. unfold pendingLimit, halfModulus. lia. Qed.

Definition PendingBound (m : AguaL.mem) : Prop :=
  forall n, ld64 m (tier0 1) (W 130) = Ok n -> U n <= pendingLimit.

Definition safeIndex : expr -> bool := controlCellIndexSafe (W 130).

Theorem safe_index i s j :
  safeIndex i = true -> evalE i s = Ok j -> U j <> U (W 130).
Proof.
  intros Safe Eval Same.
  apply (control_cell_index_safe (W 130) i s j Safe Eval).
  apply U_injective, Same.
Qed.

Lemma safe_constant w : U w <> U (W 130) -> safeIndex (Const w) = true.
Proof.
  intro Other. change (negb (X64Words.eqb w (W 130)) = true).
  apply negb_true_iff. unfold X64Words.eqb. apply Z.eqb_neq, Other.
Qed.

Lemma safe_counter base x : U base <= 40 ->
  safeIndex (Binary BAdd (Const base) (Binary BAnd (Var x) (Const (W 1)))) = true.
Proof.
  intro Small. unfold safeIndex. cbn [controlCellIndexSafe].
  apply andb_true_iff. split.
  - apply andb_true_iff. split.
    + apply X64Words.eqb_refl.
    + apply orb_true_iff. right. apply Z.ltb_lt. change (U base + 1 < 130). lia.
  - apply Z.ltb_lt. unfold wordModulus. lia.
Qed.

(** Keep the checked read itself, including its bounds failure. *)
Lemma load_store_other m a i v b j :
  (arr a <> arr b \/ U i <> U j) ->
  ld64 (set64 m a i v) b j = ld64 m b j.
Proof.
  intro Other. unfold ld64. cbn [set64 words].
  destruct (tierEq b a) eqn:Same; [|reflexivity].
  apply tierEq_eq in Same. subst b.
  destruct Other as [Different|Different]; [contradiction|].
  rewrite !getZ_word. rewrite setZ_nonnegative by exact (proj1 (U_range i)).
  rewrite nth_setAt, word_index_eq.
  assert (Distinct : X64Words.eqb i j = false).
  { unfold X64Words.eqb. apply Z.eqb_neq, Different. }
  rewrite Distinct. reflexivity.
Qed.

Theorem store m (a : tiered) i v :
  (arr a <> 1%nat \/ U i <> U (W 130)) ->
  PendingBound m -> PendingBound (set64 m a i v).
Proof.
  intros Other Bound n Read.
  rewrite (load_store_other m a i v (tier0 1) (W 130) Other) in Read.
  exact (Bound n Read).
Qed.

Lemma read_zero count i v :
  checked (getZ (repeat (W 0) count) (U i)) = Ok v -> v = W 0.
Proof.
  rewrite getZ_word.
  destruct (nth_error (repeat (W 0) count) (Z.to_nat (U i))) as [w|] eqn:At;
    [|discriminate].
  cbn [checked]. intro Read. injection Read as Same. subst v.
  apply nth_error_In in At. apply repeat_spec in At. exact At.
Qed.

Theorem initial t input pins : PendingBound (initialHeap t input pins).
Proof.
  intros n Read. unfold ld64, initialHeap, loadHeap in Read. cbn [words] in Read.
  apply read_zero in Read. rewrite Read. change (0 <= pendingLimit). unfold pendingLimit. lia.
Qed.

End AguaLPendingCell.
Print Assumptions AguaLPendingCell.safe_index.
Print Assumptions AguaLPendingCell.store.
Print Assumptions AguaLPendingCell.initial.
