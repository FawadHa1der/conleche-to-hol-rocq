(** The ordered worker needs the parameter and successor stores only
    at entry. Width and vector transport precede parameter semantics.
    The first call passes its physical store and narrow sort rows to
    the second, without assuming an intermediate observed graph. *)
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
  AguaLPendingTempReads AguaLPendingTempJoint AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempOrdered.
Module D := AguaLPendingParamFlow.
Module M := AguaLPendingMemoSortRows.
Module C := AguaLPendingLocalCalls.
Module O := AguaLPendingParamOrigins.
Module H := AguaLPendingTempRoute.
Module S := AguaLPendingTempSites.

Module X := AguaLPendingTempKeys.
Module L := AguaLPendingTempLookupPath.
Module T := AguaLPendingTempSortPath.
Module F := AguaLPendingTempFlow.
Module B := AguaLPendingTempParamBounds.
Module A := AguaLPendingTempParamPath.
Module U0 := AguaLPendingTempPrefix.
Module G := AguaLPendingWorkerGraphCode.
Module R := AguaLPendingTempReads.
Definition Prior m := B.Store m /\ T.LowRows m /\ R.Succ m.
Definition Duties root fuel actual initial :=
  T.Keys root fuel actual initial /\ X.Substitutions root fuel actual initial /\
  L.Rows root fuel actual initial.

Lemma begin_at m graph : Observed graph m -> Sorts m -> Prior m.
Proof.
  intros Seen Rows. exact (conj (A.initial_store _ _ Seen) (conj (T.table _ _ Seen Rows)
    (AguaLPendingTempSuccessors.observed _ _ Seen))).
Qed.
Lemma inputs root fuel actual initial :
  G.ordinary root = true -> root <> "slp_go" -> Prior initial ->
  Duties root fuel actual initial -> AguaLPendingTempJoint.Inputs root fuel actual initial.
Proof.
  intros Active No (Param & Sort & Start) (Writes & Subs & Lists).
  pose proof (X.keys _ _ _ _ Active Param Sort Writes) as Keys.
  split.
  - intros k s Path. destruct (Subs _ _ Path) as [Base Span].
    exact (conj Base (conj (F.sub _ _ _ _ Keys Active Start _ _ Path) Span)).
  - exact (conj (L.lookup_inputs _ _ _ _ No Lists) (F.width _ _ _ _ Keys Active Start)).
Qed.
Lemma advance root fuel args m vs t :
  G.ordinary root = true -> Prior m -> T.Keys root fuel args m ->
  run AguaCheckerSourceProgram fuel root args m = Ok (vs,t) -> Prior t.
Proof.
  intros Active (Param & Sort & Start) Writes Run.
  pose proof (X.keys _ _ _ _ Active Param Sort Writes) as Keys.
  split.
  - exact (U0.final root fuel args m B.Store A.restore (A.live_leaf root fuel args m)
      vs t Active Run Param).
  - split.
    + exact (U0.final root fuel args m T.LowRows T.restore (T.live_leaf _ _ _ _ Writes)
        vs t Active Run Sort).
    + exact (F.all _ (U0.final root fuel args m F.LowRows F.restore (F.live_leaf _ _ _ _ Keys)
        vs t Active Run (F.table _ Start))).
Qed.
Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  D.Table (iwResetMemory (heap s)) -> M.Table (iwResetMemory (heap s)) ->
  Duties "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  Duties "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Headers Table Cache Infer Whnf.
  pose proof (begin_at _ _ Seen Rows) as Initial.
  pose proof Flow as (_ & _ & _ & _ & First & _).
  pose proof (advance _ _ _ _ _ _ (proj1 G.roots) Initial (proj1 Infer) First) as Next.
  exact (AguaLPendingTempJoint.both m count last j pc v g k s t f base graph
    Start Event Flow Seen Good Rows Headers Table Cache
    (inputs _ _ _ _ (proj1 G.roots) ltac:(discriminate) Initial Infer)
    (inputs _ _ _ _ (proj2 G.roots) ltac:(discriminate) Next Whnf)).
Qed.
End AguaLPendingTempOrdered.
Print Assumptions AguaLPendingTempOrdered.both.
