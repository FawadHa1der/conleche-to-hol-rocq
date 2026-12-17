(** Recover newly inserted sort keys from their six producer sites.
    LowRows after inference follows from the original pre-inference
    heap. Adapted from AguaLPendingTempReadSites. *)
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
  AguaLPendingTempSortMemo.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSortOrdered.
Module H := AguaLPendingTempReadSites.
Module S := AguaLPendingTempSortMemo.
Module D := AguaLPendingParamFlow.
Module M := AguaLPendingMemoSortRows.
Module C := AguaLPendingLocalCalls.
Module G := AguaLPendingWorkerGraphCode.
Module U0 := AguaLPendingTempOrdered.
Module T := AguaLPendingTempSortPath.
Module L := AguaLPendingTempLookupPath.
Module R := AguaLPendingTempSubPath.

Definition Reads root fuel actual initial :=
  S.Constructors root fuel actual initial /\ S.Slots root fuel actual initial /\
  R.ReadSites root fuel actual initial /\
  L.Rows root fuel actual initial.

Lemma enter root fuel actual initial :
  G.ordinary root = true -> U0.Prior initial ->
  Reads root fuel actual initial -> H.Reads root fuel actual initial.
Proof.
  intros Active (_ & Sort & _) (Make & Slots & Rest).
  exact (conj (S.keys _ _ _ _ Active Sort Make Slots) Rest).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  D.Table (iwResetMemory (heap s)) -> M.Table (iwResetMemory (heap s)) ->
  Reads "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  Reads "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Headers Table Cache Infer Whnf.
  pose proof (U0.begin_at _ _ Seen Rows) as Initial.
  pose proof Flow as (_ & _ & _ & _ & First & _).
  pose proof (enter _ _ _ _ (proj1 G.roots) Initial Infer) as Inputs.
  pose proof (U0.advance _ _ _ _ _ _ (proj1 G.roots) Initial (proj1 Inputs) First) as Next.
  exact (H.both m count last j pc v g k s t f base graph
    Start Event Flow Seen Good Rows Headers Table Cache Inputs
    (enter _ _ _ _ (proj2 G.roots) Next Whnf)).
Qed.
End AguaLPendingTempSortOrdered.
Print Assumptions AguaLPendingTempSortOrdered.both.
