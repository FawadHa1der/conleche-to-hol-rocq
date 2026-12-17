(** All fresh sort-key obligations are now discharged from the
    observed initial stores, initial sort rows and initial memo table.
    Only level slice and lookup read obligations remain. *)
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
  AguaLPendingMemoSortFrame AguaLPendingTempMemoFlow AguaLPendingTempConstructorOrdered.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempMemoOrdered.
Module H := AguaLPendingTempConstructorOrdered.
Module D := AguaLPendingParamFlow.
Module M := AguaLPendingMemoSortRows.
Module C := AguaLPendingLocalCalls.
Module G := AguaLPendingWorkerGraphCode.
Module A := AguaLPendingTempMemoFlow.
Module F := AguaLPendingMemoSortFrame.
Module L := AguaLPendingTempLookupPath.
Module R := AguaLPendingTempSubPath.

Definition Reads root fuel actual initial :=
  R.ReadSites root fuel actual initial /\
  L.Rows root fuel actual initial.

Lemma enter root fuel actual initial :
  F.ordinaryCall root = true -> A.Table initial ->
  Reads root fuel actual initial -> H.Reads root fuel actual initial.
Proof.
  intros Active Store Rest.
  exact (conj (A.slots _ _ _ _ Active Store) Rest).
Qed.

Lemma roots : F.ordinaryCall "infer" = true /\ F.ordinaryCall "whnf" = true.
Proof. unfold F.ordinaryCall. rewrite (proj1 G.roots),(proj2 G.roots). split;reflexivity. Qed.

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
  pose proof (A.initial_table _ Cache) as Initial.
  pose proof Flow as (_ & _ & _ & _ & First & _).
  pose proof (enter _ _ _ _ (proj1 roots) Initial Infer) as Inputs.
  pose proof (A.final _ _ _ _ (proj1 roots) Initial _ _ First) as Next.
  exact (H.both m count last j pc v g k s t f base graph
    Start Event Flow Seen Good Rows Headers Table Cache Inputs
    (enter _ _ _ _ (proj2 roots) Next Whnf)).
Qed.
End AguaLPendingTempMemoOrdered.
Print Assumptions AguaLPendingTempMemoOrdered.both.
