(** Trace the third word of every saved record from the initial empty
    array through the installation fold and the final compaction. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameLevelState
  AguaLPreparedSourceRows AguaLInstallationCount AguaCheckerSourceProgram
  AguaLPendingDecode AguaLPendingSomeFrame AguaLPendingOriginStep AguaLPendingReads
  AguaLPendingPhysicalBounds AguaLPendingRowPersistent AguaLPendingReady
  AguaLPendingSourceOrder AguaLPendingChoice AguaLPendingPinFrame AguaLPendingInstallFrame AguaLPendingChoiceFold
  SourceRecordInstall CachedInstallDriver AguaLPendingRichQueue AguaLPendingRankQueue
  AguaLPendingRankReads AguaLPendingRankFold AguaLPendingSourceRank AguaLPendingChoiceSlots.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameLevelState
  AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingSomeFrame AguaLPendingOriginStep
  AguaLPendingSourceOrder AguaLPendingChoice AguaLPendingPinFrame AguaLPendingInstallFrame AguaLPendingRankFold
  AguaLPendingSourceRank AguaLPendingRichQueue CachedInstallDriver.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingRankHandoff.

Local Opaque AguaCheckerSourceProgram exec invoke U W preparedDecls pendCount decPend.

Theorem prepared input user levels base m count :
  AguaLPendingReady.Prepared input user levels base m count ->
  Widths base (preparedDecls user) -> AtRank (preparedDecls user) m.
Proof.
  intros (names & lists & graph & raw & k & signal & first & last &
    _ & State & _ & _ & RowsAt & Closed & Pins & Zero & _ & _ & Heap & EndHeap & Run) Other.
  subst base.
  assert (Fit : (Z.of_nat (List.length (preparedDecls user)) < wordModulus)%Z).
  { rewrite <- (proj1 RowsAt). exact (proj2 (U_range _)). }
  destruct (AguaLInstallationCount.traversal k first signal last
    (List.length (preparedDecls user)) (proj1 RowsAt) Run)
    as (pv & pinned & acc & folded & packed & compacted & Intern & _ & _ & Order & _ & Pack & Last).
  pose proof (state_names _ _ _ State) as Stores.
  assert (Flag : nameScratchOpen names = false).
  { rewrite <- (proj1 (proj1 Stores)).
    unfold AguaLPendingRowPersistent.Closed, AguaLPendingPhysicalBounds.Closed in Closed.
    rewrite Closed, X64Words.eqb_refl. reflexivity. }
  assert (All : forall i d, nth_error (preparedDecls user) i = Some d -> ContextAt (heap first) i d).
  { intros j d Here. exists names,levels,raw.
    exact (conj (proj1 (proj1 (proj2 RowsAt) j d) Here)
      (conj Stores (conj Flag Pins))). }
  pose proof (AguaLPendingInstallFrame.keep "intern_all_pins" _ _ _ _ _ (heap first)
    eq_refl eq_refl Intern (conj (conj eq_refl eq_refl) (conj eq_refl eq_refl))) as FrameAt.
  destruct (unchanged_call "intern_all_pins" _ _ _ _ _ eq_refl Intern) as [Before _].
  assert (Empty : AtRank (preparedDecls user) (heap pinned)).
  { intros j Inside. rewrite Before, Zero in Inside. lia. }
  assert (Start : U (W 0) = Z.of_nat (rank (preparedDecls user) 0)).
  { rewrite rank_zero, U_W. reflexivity. }
  destruct (AguaLPendingRankFold.fold _ _ _ _ _ _ _ _ Order eq_refl Fit All
    Other FrameAt Empty Start) as [Saved _].
  rewrite <- EndHeap, Last. cbn [heap setLocs setLoc].
  exact (AguaLPendingRankFold.transport _ (heap folded) (heap compacted)
    (unchanged_call "par_compact" _ _ _ _ _ eq_refl Pack) Saved).
Qed.

Theorem records input user levels base m count queue entries mode fuel pins p :
  AguaLPendingReady.Prepared input user levels base m count ->
  Widths base (preparedDecls user) -> PendR m queue ->
  aligned (preparedDecls user) queue entries ->
  install (SourceRecordInstall.immediate mode fuel pins) (preparedDecls user) initial = inr p ->
  AguaLPendingRankReads.ReadRanks m (preparedDecls user) /\ entries = pendingChecks p.
Proof.
  intros Ready Other Related Aligned Done.
  pose proof (AguaLPendingRankFold.decoded _ _ _
    (prepared _ _ _ _ _ _ Ready Other) Related) as Views.
  split.
  - exact (proj1 (AguaLPendingRankReads.iff_slots _ _ _ Related
      (AguaLPendingChoiceSlots.decoded _ _ _ _ _ _ _ Ready Related)) Views).
  - exact (proj2 (AguaLPendingRankQueue.installed _ _ _ _ _ _ _ _ _ _ _ _
      Ready Related Aligned Done) Views).
Qed.

End AguaLPendingRankHandoff.
Print Assumptions AguaLPendingRankHandoff.prepared AguaLPendingRankHandoff.records.
