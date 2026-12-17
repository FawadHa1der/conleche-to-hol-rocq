(** The infer and whnf calls need no intermediate replacement-vector,
    pool-list or interner premises. Retain the initial guarded list
    widths and the narrow pin at index 53 as explicit entry facts. *)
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
  AguaLPendingTempRuleRows AguaLPendingTempListOrdered AguaLPendingLevelMemo
  AguaLPendingTempListPublish AguaLPendingTempListRead AguaLPendingTempListSources
  AguaLPendingTempListStrings AguaLPendingTempListSites AguaLPendingTempHandles
  AguaLPendingWorkerPoolEntry AguaLPendingWorkerPoolVisit AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListEntry.
Lemma inputs root fuel args initial :
  AguaLPendingWorkerGraphCode.ordinary root = true ->
  AguaLPendingWorkerPoolEntry.node root -> AguaLPendingWorkerPoolEntry.Entry initial ->
  AguaLPendingTempListPublish.producer root = false ->
  AguaLPendingTempParamBounds.Store initial ->
  AguaLPendingTempHandles.Low (AguaLPendingLevelMemo.pinned initial) ->
  AguaLPendingTempListPublish.Inputs root fuel args initial.
Proof.
  intros Ordinary Node Entry Outside Store Narrow.
  exact (AguaLPendingTempListSources.inputs _ _ _ _ Node Entry Outside
    (AguaLPendingTempListSites.sources _ _ _ _ Ordinary Store Narrow)).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  AguaLPendingParamFlow.Table (iwResetMemory (heap s)) -> AguaLPendingMemoSortRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingTempRuleRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingTempListRead.Lists (iwResetMemory (heap s)) ->
  AguaLPendingTempHandles.Low (AguaLPendingLevelMemo.pinned (iwResetMemory (heap s))) ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Headers Table Cache Rules Lists Pin.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow) as [E1 E2].
  pose proof Flow as (_ & _ & _ & _ & First & _).
  pose proof (AguaLPendingTempParamPath.initial_store _ _ Seen) as Before.
  pose proof (AguaLPendingTempPrefix.final "infer" (inner f)
    [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) AguaLPendingTempParamBounds.Store
    AguaLPendingTempParamPath.restore (AguaLPendingTempParamPath.live_leaf _ _ _ _)
    _ _ (proj1 AguaLPendingWorkerGraphCode.roots) First Before) as After.
  assert (Kept : AguaLPendingTempHandles.Low (AguaLPendingLevelMemo.pinned (inferred f))).
  { rewrite (AguaLPendingTempListStrings.after _ _ _ _ _ _
      (proj1 (proj1 AguaLPendingWorkerPoolEntry.roots)) First). exact Pin. }
  exact (AguaLPendingTempListOrdered.both m count last j pc v g k s t f base graph
    Start Event Flow Seen Good Rows Headers Table Cache Rules Lists
    (inputs _ _ _ _ (proj1 AguaLPendingWorkerGraphCode.roots)
      (proj1 AguaLPendingWorkerPoolEntry.roots) E1 eq_refl Before Pin)
    (inputs _ _ _ _ (proj2 AguaLPendingWorkerGraphCode.roots)
      (proj2 AguaLPendingWorkerPoolEntry.roots) E2 eq_refl After Kept)).
Qed.
End AguaLPendingTempListEntry.
Print Assumptions AguaLPendingTempListEntry.both.
