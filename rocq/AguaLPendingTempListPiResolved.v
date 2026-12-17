(** Constructor store validity before every pl_arm call follows
    from the loaded execution. The only list producer condition here
    is the width of certain direct source words in promote_l_pool. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows
  AguaLPendingNameHeaders AguaLPendingParamFlow AguaLPendingMemoSortRows
  AguaLPendingLocalCalls AguaLPendingDriver AguaLPendingTempRuleRows
  AguaLPendingTempListHandoff AguaLPendingTempListAfterPi AguaLPendingTempListAfterPublished
  AguaLPendingTempListPiLeaves AguaLPendingTempListPiPrefix AguaLPendingTempListPiRows.
Import ListNotations X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiResolved.
Local Notation Inputs := AguaLPendingTempListPiLeaves.Inputs.
Local Opaque W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Theorem tables input pins : AguaLPendingTempListPiLeaves.Tables input pins.
Proof. exact (AguaLPendingTempListPiPrefix.tables input pins abiFuelM). Qed.
Theorem remaining input pins final :
  Inputs input pins final -> AguaLPendingTempListAfterPi.Remaining input pins final.
Proof.
  exact (AguaLPendingTempListPiLeaves.remaining input pins final (tables _ _)).
Qed.
Theorem persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count ->
  Inputs input pins m ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Hand Source. exact (AguaLPendingTempListAfterPublished.persistent _ _ _ _ Hand
    (remaining _ _ _ Source)).
Qed.
Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Inputs input pins m ->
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
  intros Small Hand Fresh.
  exact (AguaLPendingTempListHandoff.both input pins m count last j pc v g k s t f base graph
    Small Hand (persistent _ _ _ _ Hand Fresh)).
Qed.
Theorem selected_remaining input pins final :
  AguaLPendingTempListPiRows.Rows input pins ->
  AguaLPendingTempListAfterPi.Remaining input pins final.
Proof.
  intro Rows. exact (remaining input pins final
    (AguaLPendingTempListPiRows.inputs input pins final Rows)).
Qed.

Theorem selected_persistent input pins m count :
  AguaLPendingDriver.Handoff input pins m count ->
  AguaLPendingTempListPiRows.Rows input pins ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Hand Rows. exact (persistent input pins m count Hand
    (AguaLPendingTempListPiRows.inputs input pins m Rows)).
Qed.
End AguaLPendingTempListPiResolved.
Print Assumptions AguaLPendingTempListPiResolved.tables AguaLPendingTempListPiResolved.remaining
  AguaLPendingTempListPiResolved.persistent AguaLPendingTempListPiResolved.both
  AguaLPendingTempListPiResolved.selected_remaining AguaLPendingTempListPiResolved.selected_persistent.
