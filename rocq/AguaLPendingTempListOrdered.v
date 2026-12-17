(** The actual ordered visit supplies the agreement of all existing
    pool slices. Only the initial physical list widths and payloads
    passed to the list interner remain as list-width inputs. *)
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
  AguaLPendingTempRuleRows AguaLPendingTempReplacementOrdered
  AguaLPendingTempListRead AguaLPendingTempListPublish AguaLPendingTempListFlow
  AguaLPendingWorkerPoolEntry AguaLPendingWorkerPoolVisit AguaLPendingOperandSites
  AguaLPendingWorkerLimbSites AguaLPendingWorkerArithmetic AguaLPendingHighVisit
  AguaLPendingWorkerPoolPayload AguaLPendingWorkerPoolAccess AguaLPendingWorkerPoolSlices.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListOrdered.
Lemma agreement root fuel args initial :
  AguaLPendingWorkerPoolEntry.node root -> AguaLPendingWorkerPoolEntry.Entry initial ->
  AguaLPendingWorkerLimbSites.Bounds root fuel args initial ->
  AguaLPendingWorkerPoolSlices.Live root fuel args initial.
Proof.
  intros Node Entry Bound.
  destruct (AguaLPendingHighVisit.payloads _ _ _ _ Node Entry Bound
    (AguaLPendingWorkerArithmetic.remainder _ _ _ _ Node Entry Bound)) as [Fits Math].
  exact (AguaLPendingWorkerPoolAccess.live _ _ _ _ Node Entry
    (AguaLPendingWorkerPoolPayload.scratch _ _ _ _ Node Entry Fits Math)).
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
  AguaLPendingTempListPublish.Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  AguaLPendingTempListPublish.Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Headers Table Cache Rules Lists Infer Whnf.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow) as [E1 E2].
  destruct (AguaLPendingOperandSites.both _ _ _ _ _ _ _ _ _ _ _ Start Event Flow) as [B1 B2].
  pose proof (agreement _ _ _ _ (proj1 AguaLPendingWorkerPoolEntry.roots) E1 B1) as A1.
  pose proof (agreement _ _ _ _ (proj2 AguaLPendingWorkerPoolEntry.roots) E2 B2) as A2.
  pose proof Flow as (_ & _ & _ & _ & First & _).
  pose proof (AguaLPendingTempListFlow.final _ _ _ _ A1 Infer _ _
    (proj1 AguaLPendingWorkerGraphCode.roots) First Lists) as Mid.
  exact (AguaLPendingTempReplacementOrdered.both m count last j pc v g k s t f base graph
    Start Event Flow Seen Good Rows Headers Table Cache Rules
    (AguaLPendingTempListFlow.reads _ _ _ _ A1 Infer (proj1 AguaLPendingWorkerGraphCode.roots) Lists)
    (AguaLPendingTempListFlow.reads _ _ _ _ A2 Whnf (proj2 AguaLPendingWorkerGraphCode.roots) Mid)).
Qed.
End AguaLPendingTempListOrdered.
Print Assumptions AguaLPendingTempListOrdered.both.
