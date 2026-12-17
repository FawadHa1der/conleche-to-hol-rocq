(** An empty loaded table and the actual check_a execution suffice to
    reduce the initial Persistent obligation to reached list insertions
    and overlapping stores on rows that still exist at handoff. *)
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
  AguaLPendingTempListAfterTrace.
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
Module AguaLPendingTempListAfterLoaded.
Local Opaque AguaCheckerSourceProgram checkerTable W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Local Notation loaded := AguaLPendingSliceHandoff.loaded.
Local Notation Stores := AguaLPendingTempListAfterWrites.Stores.
Local Notation Inserts := AguaLPendingTempListAfterTrace.Inserts.

Theorem persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count ->
  Stores abiFuelM (loaded input pins) m ->
  Inserts abiFuelM (loaded input pins) m ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Hand Writes Fresh. apply (AguaLPendingTempListAfterCells.finished m
    (AguaLPendingSliceClosed.ready _ _ _ _ Hand)).
  destruct Hand as [Phase _]. unfold phaseA,run in Phase.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
    "check_a" [W 0] (State (setGlobal (initialHeap checkerTable input pins) checkerMode (W 3))
      (localsInit []))) as [[vs t]|err] eqn:Run; cbn [bind] in Phase; [|discriminate].
  injection Phase as _ Heap. subst m.
  exact (AguaLPendingTempListAfterTrace.check_a abiFuelM (loaded input pins) (heap t)
    Writes Fresh (State (loaded input pins) (localsInit [])) vs t eq_refl
    (AguaLPendingSliceHandoff.empty input pins _) Run).
Qed.

Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Stores abiFuelM (loaded input pins) m ->
  Inserts abiFuelM (loaded input pins) m ->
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
End AguaLPendingTempListAfterLoaded.
Print Assumptions AguaLPendingTempListAfterLoaded.persistent
  AguaLPendingTempListAfterLoaded.both.
