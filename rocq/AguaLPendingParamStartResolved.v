(** Replace the worker's all-row parameter assumption with
    finite name reads for actual fresh low inserts in check_a.
    Graph, expression and rule obligations are unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows
  AguaLPendingNameHeaders AguaLPendingParamFlow
  AguaLPendingLocalCalls AguaLPendingDriver AguaLPendingTempRuleRows
  AguaLPendingMemoStartResolved AguaLPendingParamStartRead.
Import ListNotations X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartResolved.
Local Opaque W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  AguaLPendingParamStartRead.Reads input pins ->
  AguaLPendingTempRuleRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Small Hand Event Order Seen Effects Sort Name Param.
  exact (AguaLPendingMemoStartResolved.both input pins m count last j pc v g k s t f base graph
    Small Hand Event Order Seen Effects Sort Name
    (AguaLPendingParamStartRead.visit input pins m count last j pc v g k s t Param Hand Event)).
Qed.
End AguaLPendingParamStartResolved.
