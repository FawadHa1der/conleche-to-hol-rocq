(** Both worker roots use the same initial table of recursor rule
    level slices. The environment and bank arrays are preserved through
    inference. Only the pool and replacement-vector premises remain
    local to intermediate calls. *)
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
  AguaLPendingTempRuleRows AguaLPendingTempRulePath.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempRuleOrdered.
Lemma active : AguaLPendingPersistentCode.active "infer" = true /\
  AguaLPendingPersistentCode.active "whnf" = true.
Proof. vm_compute. split;reflexivity. Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  AguaLPendingParamFlow.Table (iwResetMemory (heap s)) -> AguaLPendingMemoSortRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingTempRuleRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingTempRulePath.Reads "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  AguaLPendingTempRulePath.Reads "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Headers Table Cache Rules Infer Whnf.
  pose proof Flow as (_ & _ & _ & _ & First & _).
  pose proof (AguaLPendingNameFrame.call _ _ _ _ _ _ (proj1 active) First) as Keep.
  exact (AguaLPendingTempSliceOrdered.both m count last j pc v g k s t f base graph
    Start Event Flow Seen Good Rows Headers Table Cache
    (AguaLPendingTempRulePath.reads "infer" _ _ _ (proj1 active) eq_refl Rules Infer)
    (AguaLPendingTempRulePath.reads "whnf" _ _ _ (proj2 active) eq_refl (AguaLPendingTempRuleRows.transfer _ _ Keep Rules) Whnf)).
Qed.
End AguaLPendingTempRuleOrdered.
Print Assumptions AguaLPendingTempRuleOrdered.both.
