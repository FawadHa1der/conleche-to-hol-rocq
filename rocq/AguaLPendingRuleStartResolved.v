(** The rule requirement is now provenance of the level slices at the
    single handoff heap. The graph, table, sort and name premises are
    unchanged. No unconditional worker or end-to-end closure is claimed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows
  AguaLPendingNameHeaders AguaLPendingParamFlow
  AguaLPendingLocalCalls AguaLPendingDriver AguaLPendingTempRuleRows
  AguaLPendingParamNamesResolved AguaLPendingParamNamesSources AguaLPendingRuleStartHistory.
Import ListNotations X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartResolved.
Local Opaque W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  AguaLPendingParamNamesSources.Inputs input pins ->
  AguaLPendingRuleStartHistory.Histories input pins m ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Small Hand Event Order Seen Effects Sort Name Param Rules.
  exact (AguaLPendingParamNamesResolved.both input pins m count last j pc v g k s t f base graph
    Small Hand Event Order Seen Effects Sort Name Param
    (AguaLPendingRuleStartHistory.visit input pins m count last j pc v g k s t Rules Event)).
Qed.
End AguaLPendingRuleStartResolved.
