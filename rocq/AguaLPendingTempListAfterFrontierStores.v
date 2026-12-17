(** Every remaining nonconstant store occurs outside every older
    persistent levels slice. Reduce the store question to a bound at
    the first introduction of each nonempty handoff descriptor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLIwResetGraph
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaHandle AguaLArenaLevelPhysicalNodes AguaLArenaStoreReadFrame
  AguaLArenaScratchResetMemory AguaLArenaScratchResetNameFrame AguaLArenaUniverseListPhysical
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath
  AguaLPendingNameHeaders AguaLPendingParamFlow AguaLPendingMemoSortRows
  AguaLPendingLocalCalls AguaLPendingLevelMemo AguaLPendingLqEntry AguaLPendingPhysicalZero
  AguaLPendingPersistentSyntax AguaLPendingPersistentFrame AguaLPendingGraphBoundary
  AguaLPendingRange AguaLPendingPhaseB AguaLPendingItem AguaLPendingHighVisit
  AguaLPendingScratchPool AguaLPendingPoolHistory AguaLPendingPoolArithmetic
  AguaLPendingSliceClosed AguaLPendingDriver AguaLPendingTempHandles
  AguaLPendingTempRuleRows AguaLPendingTempListFresh AguaLPendingTempListRead
  AguaLPendingTempListEntry AguaLPendingTempListHandoff AguaCheckerSourceProgram
  AguaLAbiLayout AguaLAbiInitialHeap AguaLDriverPhases AguaCheckerTable AguaCheckerModeCode
  AguaLPendingSliceHandoff AguaLPendingTempListAfterCells AguaLPendingTempListAfterWrites
  AguaLPendingTempListAfterTrace AguaLPendingTempListAfterLoaded
  AguaLPendingTempListAfterProducers AguaLPendingSliceRows AguaLPendingSliceIntern
  AguaLPendingSliceTrace AguaLPendingTempListAfterRemaining AguaLPendingTempListAfterStoreCases
  AguaLPendingTempListAfterScratch AguaLPendingTempListAfterDirect
  AguaLPendingTempListAfterParsed AguaLPendingTempListAfterDivision
  AguaLPendingTempListAfterPiStore AguaLPendingTempListAfterPi AguaLPendingTempListAfterPiJoin
  AguaLPendingTempListAfterFrontier AguaLPendingTempListAfterFrontierInsert
  AguaLPendingTempListAfterFrontierShape AguaLPendingTempListAfterFrontierTrace
  AguaLPendingTempListAfterFrontierReach AguaLPendingTempListAfterFrontierCopy.
Import AguaLPendingTempListAfterWrites AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingTempListAfterCells.
Import AguaLAbiLayout AguaLAbiInitialHeap AguaLDriverPhases.
Import ListNotations X64Words AguaL AguaLIwReset AguaLArenaMemory AguaLArenaSchemas
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaLArenaScratchResetMemory
  AguaLArenaScratchResetNameFrame AguaLArenaUniverseListPhysical
  AguaLPendingPhaseB AguaLPendingItem AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierStores.
Local Notation loaded := AguaLPendingSliceHandoff.loaded.
Local Notation Remaining := AguaLPendingTempListAfterPi.Remaining.
Local Notation Publishes := AguaLPendingTempListAfterFrontierInsert.Publishes.
Local Notation rest := AguaLPendingTempListAfterPiJoin.rest.
Local Notation isolated := AguaLPendingTempListAfterFrontierShape.isolated.
Local Notation covered := AguaLPendingTempListAfterFrontierReach.covered.
Lemma cases owner : rest owner = true ->
  owner = "pool_copy0" \/ (isolated owner = false /\ covered owner = true).
Proof.
  unfold AguaLPendingTempListAfterPiJoin.rest. intro Pick.
  apply existsb_exists in Pick as [f [Names Same]]. apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction;
    first [left;reflexivity|right;split;reflexivity].
Qed.
Local Opaque AguaCheckerSourceProgram checkerTable W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Theorem stores input pins final : Publishes input pins final ->
  AguaLPendingTempListAfterPiJoin.Others abiFuelM (loaded input pins) final.
Proof.
  intros Insert owner k tier j e s u x v i o n Writer Known Path Tag Index Value Slot Low Row End Room Hit.
  exfalso. destruct (cases _ Writer) as [Copy|[Main Other]].
  - exact (AguaLPendingTempListAfterFrontierCopy.reached input pins final Insert
      _ _ _ _ Path Copy x i o n Index Row End Room Hit).
  - pose proof (AguaLPendingTempListAfterFrontierTrace.reached input pins final Insert
      _ _ _ _ Path Main) as Valid.
    pose proof (AguaLPendingTempListAfterFrontier.old_cell _ _ _ _ _ _ Valid Row End Room Hit) as Upper.
    destruct (AguaLPendingTempListAfterFrontierReach.position input pins _ _ _ _ _ _ _ _
      Path Other Tag Index) as [Tier Lower].
    rewrite Tier in Low.
    rewrite (AguaLPendingTempListAfterFrontier.active _ (proj1 Valid) Low) in Upper.
    lia.
Qed.
Theorem persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count ->
  Publishes input pins m ->
  Remaining input pins m ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Hand Writes Fresh.
  exact (AguaLPendingTempListAfterPiJoin.persistent _ _ _ _ Hand
    (stores _ _ _ Writes) Fresh).
Qed.

Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Publishes input pins m ->
  Remaining input pins m ->
  Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  AguaLPendingParamFlow.Table (iwResetMemory (heap s)) ->
  AguaLPendingMemoSortRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingTempRuleRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Small Hand Writes Fresh.
  exact (AguaLPendingTempListHandoff.both input pins m count last j pc v g k s t f base graph
    Small Hand (persistent _ _ _ _ Hand Writes Fresh)).
Qed.
End AguaLPendingTempListAfterFrontierStores.
Print Assumptions AguaLPendingTempListAfterFrontierStores.stores
  AguaLPendingTempListAfterFrontierStores.persistent
  AguaLPendingTempListAfterFrontierStores.both.
