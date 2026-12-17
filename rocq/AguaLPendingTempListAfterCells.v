(** Persistent level payloads at the actual physical addresses.
    Watch a row only once the same descriptor is live both now and
    at handoff. The known phase-A bounds will discharge [Inside] at
    handoff, including the empty slice just beyond the low tier. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaMemory AguaLArenaSlots AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaPoolReadback AguaLArenaHandleBitOps
  AguaLArenaUniverseListPhysical AguaLArenaScratchResetPoolLaws
  AguaLPendingSliceRows AguaLPendingTempHandles AguaLPendingTempListCopy
  AguaLPendingTempListFresh AguaLPendingTempListHandoff AguaLPendingScratchPool.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaMemory AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolReadback AguaLArenaHandleBitOps AguaLArenaUniverseListPhysical
  AguaLArenaScratchResetPoolLaws AguaLPendingSliceRows AguaLPendingTempHandles.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterCells.
Local Opaque W U add.
Definition Inside o n := U o + U n <= 1099511627776.
Definition Covers o n x := U o <= U x < U o + U n.
Definition Fit m o n := forall x, Covers o n x -> Low (readWord m (tier0 0) x).
Definition Mark final m f i o n :=
  f = Ls -> Pick final Ls i o n -> Inside o n -> Fit m o n.
Definition Valid final m := Good (Mark final m) m.

Lemma low_read m x : U x < 1099511627776 ->
  poolRead m x = readWord m (tier0 0) x.
Proof.
  intro Room.
  assert (Tier : poolTier x = W 0).
  { apply X64Words.eqb_spec. exact (proj2 (scratch_pool_low_iff _) Room). }
  assert (Index : poolIndex x = x).
  { apply U_injective. rewrite pool_index_unsigned. apply Z.mod_small.
    exact (conj (proj1 (U_range _)) Room). }
  unfold poolRead. rewrite Tier,Index. reflexivity.
Qed.
Lemma index o n j : Inside o n -> 0 <= j < U n ->
  U (add o (W j)) = U o + j.
Proof.
  unfold Inside. intros Room Limit.
  pose proof (U_range o). pose proof (U_range n).
  rewrite add_unsigned,(word_constant_value j) by (unfold wordModulus in *;lia).
  apply Z.mod_small. unfold wordModulus in *. lia.
Qed.

Lemma payload m o n : Inside o n ->
  (Fit m o n <-> AguaLPendingTempListFresh.Payload m o n).
Proof.
  intro Room. split.
  - intro Before. apply AguaLPendingTempListCopy.payload. intros j Limit.
    pose proof (index _ _ _ Room Limit) as Address.
    rewrite low_read by (unfold Inside in Room;lia).
    apply Before. unfold Covers. lia.
  - intros All x Hit.
    set (j := U x - U o).
    assert (Limit : 0 <= j < U n) by (unfold j;unfold Covers in Hit;lia).
    assert (At : add o (W j) = x).
    { apply U_injective. rewrite (index _ _ _ Room Limit). unfold j. lia. }
    rewrite <- low_read by (unfold Inside,Covers in *;lia).
    apply (proj1 (Forall_forall _ _) All).
    unfold poolWords. change (W 0) with (W (Z.of_nat 0)).
    rewrite pool_words_sequence. apply in_map_iff. exists (Z.to_nat j).
    split;[rewrite Z2Nat.id by lia; now rewrite At|apply in_seq;lia].
Qed.

Lemma finished final : AguaLPendingScratchPool.Ready final ->
  Valid final final -> AguaLPendingTempListHandoff.Persistent final.
Proof.
  intros [_ [_ [Bounds _]]] All i Live.
  set (o := field (constructorSchema CLevels) final (W 0) i (W 0)).
  set (n := field (constructorSchema CLevels) final (W 0) i (W 1)).
  assert (Row : Pick final Ls i o n) by exact (conj Live (conj eq_refl eq_refl)).
  pose proof (Bounds i Live) as Room.
  exact (proj1 (payload final o n Room) (All Ls i o n Row eq_refl Row Room)).
Qed.

Definition Kept final m t :=
  forall i o n, Pick m Ls i o n -> Pick final Ls i o n -> Inside o n ->
  Fit m o n -> Fit t o n.
Lemma change_pool final m t : Kept final m t -> Valid final m -> Good (Mark final t) m.
Proof.
  intros Keep Before f i o n Row Eq End Bound. subst f.
  exact (Keep _ _ _ Row End Bound (Before _ _ _ _ Row eq_refl End Bound)).
Qed.
Lemma stable final m t :
  words t (tier0 0) = words m (tier0 0) -> Kept final m t.
Proof.
  intros Same i o n _ _ _ Width x Hit.
  unfold readWord. rewrite Same. exact (Width x Hit).
Qed.

Lemma store m a i v o n :
  (a = tier0 0 -> Covers o n i -> Low v) ->
  Fit m o n -> Fit (set64 m a i v) o n.
Proof.
  intros At Before x Hit. rewrite read_word_set64.
  destruct (tierEq (tier0 0) a && X64Words.eqb i x && bound i (words m a)) eqn:Test;
    [|exact (Before _ Hit)].
  apply andb_true_iff in Test as [Pair _]. apply andb_true_iff in Pair as [Array Eq].
  apply X64Words.eqb_spec in Eq. subst x.
  exact (At (eq_sym (@AguaLBceFacts.tierEq_eq _ _ Array)) Hit).
Qed.

Lemma byte_value b : Low (W (UB b)).
Proof.
  unfold Low. pose proof (UB_range b).
  rewrite word_constant_value by (unfold wordModulus;lia). lia.
Qed.
Lemma byte_copy a bs o n len m dst src :
  Fit m o n -> Fit (copy8w m a dst bs src len) o n.
Proof.
  revert m dst src. induction len as [|len IH]; intros m dst src Before;
    [exact Before|].
  cbn [copy8w]. apply IH. apply store;[intros;apply byte_value|exact Before].
Qed.
End AguaLPendingTempListAfterCells.
Print Assumptions AguaLPendingTempListAfterCells.payload
  AguaLPendingTempListAfterCells.finished
  AguaLPendingTempListAfterCells.store
  AguaLPendingTempListAfterCells.byte_copy.
