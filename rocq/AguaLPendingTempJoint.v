(** Discharge the two raw tag-four conditions for a live worker visit.
    The remaining local obligations refer to earlier substitution arguments,
    the lookup vector, and the width of guarded successor reads. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows
  AguaLPendingNameHeaders AguaLPendingParamFlow AguaLPendingMemoSortRows
  AguaLPendingLocalCalls AguaLPendingParamOrigins AguaLPendingLqPath
  AguaLPendingParamJoint AguaLPendingTempRoute AguaLPendingTempSites
  AguaLPendingTempSuccessors.
Import ListNotations X64Words AguaL AguaLIwReset AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempJoint.
Module D := AguaLPendingParamFlow.
Module M := AguaLPendingMemoSortRows.
Module C := AguaLPendingLocalCalls.
Module O := AguaLPendingParamOrigins.
Module H := AguaLPendingTempRoute.
Module S := AguaLPendingTempSites.

Definition Inputs root fuel actual initial :=
  S.SubInputs root fuel actual initial /\
  S.LookupInputs root fuel actual initial /\
  H.Width root fuel actual initial.

Lemma width root fuel actual initial :
  (forall k s, Reach root fuel actual initial "lv_intern" (Datatypes.S k) O.node s ->
     exists graph, Observed graph (heap s)) ->
  H.Width root fuel actual initial.
Proof.
  intros Sites k s At. destruct (Sites _ _ At) as [graph Seen].
  exact (AguaLPendingTempSuccessors.observed graph _ Seen).
Qed.

Lemma raw root fuel actual initial :
  root <> "lv_intern" -> Inputs root fuel actual initial ->
  O.Raw root fuel actual initial.
Proof.
  intros Outside (Sub & Lookup & Width).
  exact (S.raw root fuel actual initial Sub Lookup Outside Width).
Qed.

Theorem both m count last j pc v g k s t f base graph :
  Ready m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  D.Table (iwResetMemory (heap s)) -> M.Table (iwResetMemory (heap s)) ->
  Inputs "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) ->
  Inputs "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) ->
  C.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  C.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Start Event Flow Seen Good Rows Headers Table Cache Infer Whnf.
  exact (AguaLPendingParamJoint.both m count last j pc v g k s t f base graph
    Start Event Flow Seen Good Rows Headers Table Cache
    (raw "infer" _ _ _ ltac:(discriminate) Infer)
    (raw "whnf" _ _ _ ltac:(discriminate) Whnf)).
Qed.
End AguaLPendingTempJoint.
Print Assumptions AguaLPendingTempJoint.width AguaLPendingTempJoint.raw
  AguaLPendingTempJoint.both.
