(** The selected scratch list payload and the resulting persistent
    list condition depend only on the actual path and handoff.
    The other visit, order and table premises remain explicit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows
  AguaLPendingNameHeaders AguaLPendingParamFlow AguaLPendingMemoSortRows
  AguaLPendingLocalCalls AguaLPendingDriver AguaLPendingTempRuleRows
  AguaLPendingTempListHandoff AguaLPendingTempListAfterPi AguaLPendingTempListAfterPublished
  AguaLPendingTempListPiResolved AguaLPendingTempListPiRows AguaLPendingTempListPiGeometry
  AguaLPendingTempListScratchFresh AguaLPendingTempListScratchStores.
Import ListNotations X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchResolved.
Local Opaque W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Theorem rows input pins : AguaLPendingTempListPiRows.Rows input pins.
Proof.
  exact (AguaLPendingTempListPiGeometry.rows input pins
    (AguaLPendingTempListScratchFresh.fresh input pins)
    (AguaLPendingTempListScratchStores.stores input pins)).
Qed.
Theorem remaining input pins final : AguaLPendingTempListAfterPi.Remaining input pins final.
Proof.
  exact (AguaLPendingTempListPiResolved.selected_remaining input pins final (rows _ _)).
Qed.
Theorem persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count -> AguaLPendingTempListHandoff.Persistent m.
Proof.
  intro Hand. exact (AguaLPendingTempListPiResolved.selected_persistent input pins m count Hand (rows _ _)).
Qed.
Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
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
  intros Small Hand.
  exact (AguaLPendingTempListHandoff.both input pins m count last j pc v g k s t f base graph
    Small Hand (persistent _ _ _ _ Hand)).
Qed.
End AguaLPendingTempListScratchResolved.
