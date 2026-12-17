(** Six actual producers and the full-word writes which could
    overlap a live CLevels payload remain. The reserve and the
    array-144 producer have no conditions at all. *)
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
  AguaLPendingSliceTrace.
Import AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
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
Module AguaLPendingTempListAfterRemaining.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram checkerTable W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Local Notation loaded := AguaLPendingSliceHandoff.loaded.
Local Notation Stores := AguaLPendingTempListAfterWrites.Stores.
Local Notation Inserts := AguaLPendingTempListAfterTrace.Inserts.

Definition remaining owner := existsb (String.eqb owner)
  ["intern_ls_iw";"node_const";"pi_ls";"pre_node_const";"rom_levels";"str_ls1"].
Lemma cases owner :
  allowed owner "intern_ls" = true ->
  (owner = "spn_ls" \/ owner = "intern_reserved_pins") \/ remaining owner = true.
Proof.
  intro Allowed. unfold allowed in Allowed. apply existsb_exists in Allowed.
  destruct Allowed as (name & InNames & Match). apply String.eqb_eq in Match. subst owner.
  change (In name ["intern_ls_iw";"intern_reserved_pins";"node_const";"pi_ls";
    "pre_node_const";"rom_levels";"spn_ls";"str_ls1"]) in InNames.
  destruct InNames as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]]]]; subst name;
    first [right;reflexivity|left;left;reflexivity|left;right;reflexivity].
Qed.

Definition Remaining fuel initial final :=
  forall owner k outputs args s replies t i o n,
    remaining owner = true ->
    site fuel initial owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
    evalArgs args s = Ok [o;n] ->
    invoke P (exec P k) "intern_ls" [o;n] s = Ok (replies,t) ->
    Inserted k Ls (heap s) "ls_push" [] i o n ->
    Pick final Ls i o n -> Inside o n -> n <> W 0 ->
    AguaLPendingTempListFresh.Payload (heap s) o n.

Lemma inserts fuel initial final :
  Remaining fuel initial final -> Inserts fuel initial final.
Proof.
  intros Rest owner k outputs args s replies t i o n Allowed Path Args Run New End Room Nonempty.
  destruct (cases _ Allowed) as [Ready|Other].
  - exact (AguaLPendingTempListAfterProducers.ready _ _ _ _ _ _ _ _ _ Ready Path Args).
  - exact (Rest _ _ _ _ _ _ _ _ _ _ Other Path Args Run New End Room Nonempty).
Qed.

Theorem persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count ->
  Stores abiFuelM (loaded input pins) m ->
  Remaining abiFuelM (loaded input pins) m ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Hand Writes Fresh.
  exact (AguaLPendingTempListAfterLoaded.persistent _ _ _ _ Hand Writes
    (inserts _ _ _ Fresh)).
Qed.

Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Stores abiFuelM (loaded input pins) m ->
  Remaining abiFuelM (loaded input pins) m ->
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
End AguaLPendingTempListAfterRemaining.
Print Assumptions AguaLPendingTempListAfterRemaining.persistent
  AguaLPendingTempListAfterRemaining.both.
