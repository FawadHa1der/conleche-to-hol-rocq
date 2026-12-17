(** Use the saved offset and length in the reached CLevels row.
    No separate assumptions on the replacement locals are needed.
    Physical list widths remain required at the three reader sites. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows
  AguaLPendingNameHeaders AguaLPendingParamFlow AguaLPendingMemoSortRows
  AguaLPendingLocalCalls AguaLPendingParamOrigins AguaLPendingLqPath
  AguaLPendingParamJoint AguaLPendingTempRoute AguaLPendingTempSites
  AguaLPendingTempSuccessors AguaLPendingTempKeys AguaLPendingTempLookupPath
  AguaLPendingTempSortPath AguaLPendingTempFlow AguaLPendingTempParamBounds
  AguaLPendingTempParamPath AguaLPendingTempPrefix AguaLPendingWorkerGraphCode
  AguaLPendingTempOrdered AguaLPendingTempSubPath AguaLPendingTempReadSites
  AguaLPendingTempSliceOrdered AguaLPendingNameFrame AguaLPendingPersistentCode
  AguaLPendingTempRuleRows AguaLPendingTempRuleOrdered AguaLPendingTempReplacementPath.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempReplacementOrdered.
Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  AguaLPendingParamFlow.Table (iwResetMemory (heap s)) -> AguaLPendingMemoSortRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingTempRuleRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingTempReplacementPath.Reads "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  AguaLPendingTempReplacementPath.Reads "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Headers Table Cache Rules Infer Whnf.
  exact (AguaLPendingTempRuleOrdered.both m count last j pc v g k s t f base graph
    Start Event Flow Seen Good Rows Headers Table Cache Rules
    (AguaLPendingTempReplacementPath.reads "infer" _ _ _ eq_refl Infer)
    (AguaLPendingTempReplacementPath.reads "whnf" _ _ _ eq_refl Whnf)).
Qed.
End AguaLPendingTempReplacementOrdered.
Print Assumptions AguaLPendingTempReplacementOrdered.both.
