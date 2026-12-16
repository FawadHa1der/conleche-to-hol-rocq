(** A successful ordered traversal already contains a worker call for
    every decoded row. Pair that call with its own reset, heap chain
    and completion. Only those matching executions enter the remaining
    correspondence premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax CachedState CachedPending
  X64Words AguaL AguaLIwReset AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPreparedSourceRows AguaLPendingDriver AguaLPendingPhaseB
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingReady AguaLPendingRichQueue
  AguaLPendingVisits AguaLPendingLevelMemo AguaLPendingLqReset
  AguaLPendingReadbackGrowth AguaLPendingWorkerOrder AguaLPendingWorkerMatch.
Import ListNotations X64Words AguaL AguaLIwReset AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPreparedSourceRows AguaLPendingDriver AguaLPendingPhaseB
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingReady AguaLPendingRichQueue
  AguaLPendingVisits AguaLPendingLevelMemo AguaLPendingLqReset
  AguaLPendingReadbackGrowth AguaLPendingWorkerOrder AguaLPendingWorkerMatch.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingOrderedWalk.

Local Opaque preparedDecls U W queueOf CachedPending.walk decPend iwResetMemory.

Definition Remaining input m count last user levels base entries mode fe :=
  forall j pc entry v g k s t f,
    j < Z.to_nat (U count) ->
    nth_error (queueOf m (Z.to_nat (U count))) j = Some pc ->
    nth_error entries j = Some entry ->
    at_position (preparedDecls user) pc entry ->
    Prepared input user levels base m count ->
    RowsAt levels base (preparedDecls user) pc ->
    Visit m count last j pc v g k s t ->
    AguaLPendingWorkerOrder.Ordered k v g (vg pc) (heap s) (heap t) f ->
    (exists later, Extends levels base later (heap s)) /\
    Correspondence mode fe entry (vg pc) k v levels base (heap s) (heap t) f.

Theorem walk input pins m count last user levels base entries mode fe :
  Handoff input pins m count -> PendingRun m count last ->
  Prepared input user levels base m count ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  PendR m (queueOf m (Z.to_nat (U count))) ->
  aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries ->
  Remaining input m count last user levels base entries mode fe ->
  CachedPending.walk mode fe entries = inr tt.
Proof.
  intros Hand Run Ready Pin [_ Decode _] [Len Align] Rules.
  apply (proj2 (CachedPending.walk_success entries mode fe)).
  apply Forall_forall. intros entry Member.
  destruct (@In_nth_error _ _ _ Member) as [j Found].
  assert (Inside : j < List.length (queueOf m (Z.to_nat (U count)))).
  { rewrite <- Len. apply nth_error_Some. rewrite Found. discriminate. }
  destruct (Align j Inside) as (other & Here & Position).
  rewrite Found in Here. injection Here as Same. subst other.
  pose proof (Decode j Inside) as Dec.
  pose proof (nth_error_nth' (queueOf m (Z.to_nat (U count))) defaultPending Inside) as At.
  rewrite queue_length in Inside.
  pose proof (AguaLPendingReady.source _ _ _ _ _ _ _ _ _ Hand Ready Inside Dec) as Rows.
  destruct (AguaLPendingVisits.visit _ _ _ _ _ Run Inside Dec) as
    (v & g & k & s & t & Event).
  destruct (AguaLPendingWorkerOrder.visit _ _ _ _ _ _ _ _ _ _ Event) as [f FlowAt].
  destruct (Rules _ _ _ _ _ _ _ _ _ Inside At Found Position Ready Rows Event FlowAt)
    as [[later Growth] Sim].
  apply (proj1 (CachedPending.fresh_success mode fe entry)).
  exact (AguaLPendingWorkerMatch.visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Pin Hand Inside Ready Rows Position Event FlowAt Growth Sim).
Qed.
End AguaLPendingOrderedWalk.
Print Assumptions AguaLPendingOrderedWalk.walk.
