(** Recover the exact subsequence of prepared declarations in the live
    PEND array. The compaction following the fold preserves every slot.
    The declaration position is decoded from the second word of that slot. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameLevelState
  AguaLPreparedSourceRows AguaLInstallationCount AguaCheckerSourceProgram
  AguaLPendingDecode AguaLPendingSomeFrame AguaLPendingOriginStep AguaLPendingReads
  AguaLPendingPhysicalBounds AguaLPendingRowPersistent AguaLPendingReady
  AguaLPendingSourceOrder AguaLPendingChoice AguaLPendingPinFrame AguaLPendingChoiceFold.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameLevelState
  AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingSomeFrame AguaLPendingOriginStep
  AguaLPendingSourceOrder AguaLPendingChoice AguaLPendingPinFrame AguaLPendingChoiceFold.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingChoiceSlots.

Local Opaque AguaCheckerSourceProgram exec invoke U W preparedDecls pendCount decPend.

Lemma prepared_slots input user levels base m count :
  AguaLPendingReady.Prepared input user levels base m count ->
  Slots m 0 (indices 0 (preparedDecls user)) /\
  (Z.of_nat (List.length (preparedDecls user)) < wordModulus)%Z.
Proof.
  intros (names & lists & graph & raw & k & signal & first & last &
    _ & State & _ & _ & RowsAt & Closed & Pins & Zero & _ & _ & Heap & EndHeap & Run).
  subst base.
  assert (Fit : (Z.of_nat (List.length (preparedDecls user)) < wordModulus)%Z).
  { rewrite <- (proj1 RowsAt). exact (proj2 (U_range _)). }
  split; [|exact Fit].
  destruct (AguaLInstallationCount.traversal k first signal last
    (List.length (preparedDecls user)) (proj1 RowsAt) Run)
    as (pv & pinned & acc & folded & packed & compacted & Intern & _ & _ & Order & _ & Pack & Last).
  pose proof (state_names _ _ _ State) as Stores.
  assert (Flag : nameScratchOpen names = false).
  { rewrite <- (proj1 (proj1 Stores)).
    unfold AguaLPendingRowPersistent.Closed, AguaLPendingPhysicalBounds.Closed in Closed.
    rewrite Closed, X64Words.eqb_refl. reflexivity. }
  assert (All : Rows (heap first) 0 (preparedDecls user)).
  { intros j d Here. exists names,levels,raw.
    exact (conj (proj1 (proj1 (proj2 RowsAt) j d) Here)
      (conj Stores (conj Flag Pins))). }
  pose proof (preserve "intern_all_pins" _ _ _ _ _ (heap first)
    eq_refl eq_refl Intern (conj eq_refl eq_refl)) as FrameAt.
  destruct (slots _ _ _ _ _ _ _ Order FrameAt (preparedDecls user) eq_refl All)
    as [_ [Size Reads]].
  destruct (unchanged_call "intern_all_pins" _ _ _ _ _ eq_refl Intern) as [Before _].
  destruct (unchanged_call "par_compact" _ _ _ _ _ eq_refl Pack) as [After Array].
  cbn [heap setLocs setLoc] in After, Array.
  rewrite Before, Zero in Size, Reads.
  rewrite <- EndHeap, Last. cbn [heap setLocs setLoc].
  split; [exact (eq_trans After Size)|].
  intros j i Here. destruct (Reads j i Here) as (g & v & Entry).
  exists g,v. unfold Stored. rewrite Array. exact Entry.
Qed.

Theorem decoded input user levels base m count queue :
  AguaLPendingReady.Prepared input user levels base m count ->
  PendR m queue ->
  map pos queue = indices 0 (preparedDecls user).
Proof.
  intros Ready [Size Decode _].
  destruct (prepared_slots _ _ _ _ _ _ Ready) as [[Number All] Fit].
  assert (Length : List.length queue = List.length (indices 0 (preparedDecls user))).
  { exact (eq_trans (eq_sym Size) Number). }
  apply (@nth_ext nat _ _ (pos defaultPending) 0).
  - rewrite map_length. exact Length.
  - intros j Inside. rewrite map_length in Inside. rewrite map_nth.
    set (i := nth j (indices 0 (preparedDecls user)) 0).
    assert (At : nth_error (indices 0 (preparedDecls user)) j = Some i).
    { apply nth_error_nth'. rewrite <- Length. exact Inside. }
    destruct (All j i At) as (g & v & _ & Index & _).
    destruct (proj1 (indices_zero _ _) (nth_error_In _ _ At)) as (d & Here & _).
    assert (Range : i < List.length (preparedDecls user)).
    { apply nth_error_Some. rewrite Here. discriminate. }
    destruct (proj1 (decPend_spec _ _ _) (Decode j Inside))
      as (h & x & y & _ & Read & _ & _ & Position & _).
    unfold AguaLPendingReads.records in Index.
    change (nth_error (words m (tier0 137)) (3*j+1) = Some (W (Z.of_nat i))) in Index.
    rewrite Index in Read. injection Read as Word. subst x.
    rewrite <- Position, word_constant_value by lia. apply Nat2Z.id.
Qed.

End AguaLPendingChoiceSlots.
Print Assumptions AguaLPendingChoiceSlots.decoded.
