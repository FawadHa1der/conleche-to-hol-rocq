(** Scratch payloads use the actual backing array. Covers is stated
    at physical word indices; the equivalence below justifies using
    those exact indices in place of poolWords. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLArenaMemory AguaLArenaSlots
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolReadback AguaLArenaHandleBitOps
  AguaLPendingTempListAfterCells AguaLPendingTempListPiResult AguaLPendingTempListPiScratch.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolReadback AguaLArenaHandleBitOps
  AguaLPendingTempListPiScratch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiCells.
Local Notation Direct := AguaLPendingTempListPiResult.Direct.
Local Notation H := (Tiered 0 true).
Lemma high : tierA 0 (W 1) = H.
Proof. reflexivity. Qed.
Local Opaque W U add.
Definition Fit m o n := forall x, Covers o n x -> Direct (readWord m H x).
Definition Inside o n := 1099511627776 <= U o /\ U o + U n < 2199023255552.
Lemma inside m i o n :
  poolTier (poolTop m) = W 1 -> Geometry m i o n -> Inside o n.
Proof.
  intros Top [Lower Bound]. split;[exact Lower|].
  apply (f_equal U) in Top. rewrite pool_tier_unsigned,one_unsigned in Top.
  pose proof (Z.div_mod (U (poolTop m)) 1099511627776 ltac:(lia)).
  pose proof (Z.mod_pos_bound (U (poolTop m)) 1099511627776 ltac:(lia)). lia.
Qed.
Lemma address o n j :
  Inside o n -> 0 <= j < U n ->
  poolTier (add o (W j)) = W 1 /\
  1099511627776 + U (poolIndex (add o (W j))) = U o + j.
Proof.
  intros [Lower Bound] Limit.
  assert (Eq : U (add o (W j)) = U o + j).
  { rewrite add_unsigned,(word_constant_value j) by
      (pose proof (U_range n);unfold wordModulus in *;lia).
    apply Z.mod_small. unfold wordModulus. lia. }
  assert (Tier : U (add o (W j)) / 1099511627776 = 1).
  { symmetry. apply Z.div_unique with (r:=U o+j-1099511627776);[left;lia|lia]. }
  split.
  - apply U_injective. rewrite pool_tier_unsigned,one_unsigned. exact Tier.
  - rewrite pool_index_unsigned.
    pose proof (Z.div_mod (U (add o (W j))) 1099511627776 ltac:(lia)) as D.
    rewrite Tier in D. lia.
Qed.
Lemma payload m i o n : Inside o n -> (Fit m o n <-> Payload m i o n).
Proof.
  intro Room. unfold Payload,poolWords. change (W 0) with (W (Z.of_nat 0)).
  rewrite pool_words_sequence. split.
  - intro Fit0. apply Forall_forall. intros v InList.
    apply in_map_iff in InList as (j & Same & InRange). subst v. apply in_seq in InRange.
    destruct (address o n (Z.of_nat j) Room ltac:(lia)) as [Tag Base].
    unfold poolRead. rewrite Tag,high. apply Fit0. unfold Covers. lia.
  - intros All x Hit. set (j := 1099511627776 + U x - U o).
    assert (Limit : 0 <= j < U n) by (unfold j;unfold Covers in Hit;lia).
    destruct (address o n j Room Limit) as [Tag Base].
    assert (At : poolIndex (add o (W j)) = x).
    { apply U_injective. unfold j in Base. lia. }
    apply (proj1 (Forall_forall _ _) All). apply in_map_iff. exists (Z.to_nat j).
    split;[|apply in_seq;lia]. rewrite Z2Nat.id by lia.
    unfold poolRead. rewrite Tag,high,At. reflexivity.
Qed.
Definition Kept m t := forall i o n, poolTier (poolTop m) = W 1 ->
  Pick m i o n -> Geometry m i o n -> Fit m o n -> Fit t o n.
Lemma stable m t : words t H = words m H -> forall o n, Fit m o n -> Fit t o n.
Proof.
  intros Same o n Width x Hit.
  unfold readWord. rewrite Same. exact (Width x Hit).
Qed.
Lemma store m a i v o n :
  (a = Tiered 0 true -> Covers o n i -> Direct v) ->
  Fit m o n -> Fit (set64 m a i v) o n.
Proof.
  intros At Before x Hit. rewrite read_word_set64.
  destruct (tierEq (Tiered 0 true) a && X64Words.eqb i x && bound i (words m a)) eqn:Test;
    [|exact (Before _ Hit)].
  apply andb_true_iff in Test as [Pair _]. apply andb_true_iff in Pair as [Array Eq].
  apply X64Words.eqb_spec in Eq. subst x.
  exact (At (eq_sym (@AguaLBceFacts.tierEq_eq _ _ Array)) Hit).
Qed.

Lemma byte_copy a bs o n len m dst src :
  Fit m o n -> Fit (copy8w m a dst bs src len) o n.
Proof.
  revert m dst src. induction len as [|len IH]; intros m dst src Before;
    [exact Before|].
  cbn [copy8w]. apply IH. apply store;[intros _ _ _;apply AguaLPendingTempListAfterCells.byte_value|exact Before].
Qed.
End AguaLPendingTempListPiCells.
Print Assumptions AguaLPendingTempListPiCells.payload AguaLPendingTempListPiCells.store
  AguaLPendingTempListPiCells.byte_copy.
