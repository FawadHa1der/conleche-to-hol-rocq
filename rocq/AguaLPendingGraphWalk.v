(** Derive the worker's graph extension from a closed installed heap and
    the successful calls strictly before the current visit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Strings.String ZArith.ZArith.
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
From ConLeche Require Import AguaLPendingOrderedWalk AguaLPendingGraphState
  AguaLPendingGraphVisit AguaLArenaNameLevelInvariant.
Import AguaLPendingOrderedWalk AguaLPendingGraphState AguaLPendingGraphVisit.
Module AguaLPendingGraphWalk.
Local Opaque U preparedDecls queueOf.

Definition Installed levels base m :=
  exists x, lg x = levels /\ Observed x base /\ Grown x m.

Lemma prepared_graph input user levels base m count :
  Prepared input user levels base m count ->
  exists x, lg x = levels /\ Observed x base.
Proof.
  intros (names & lists & graph & declarations & k & signal & first & last &
    _ & Shared & Us & Es & _).
  exists (Graphs names levels lists graph). split; [reflexivity|].
  exact (conj (AguaLArenaNameLevelInvariant.constructed_state_invariant _ _ _ Shared)
    (conj Us Es)).
Qed.

Theorem entry levels base m count last j pc v g k s t :
  Installed levels base m ->
  (0 < j -> Previous m count j) ->
  Visit m count last j pc v g k s t ->
  exists later, Extends levels base later (heap s).
Proof.
  intros (x & <- & Obs & Grow) Earlier Event.
  assert (Prefix : Previous m count j).
  { destruct j.
    - intros tag _ i start fuel evs entered a b cvs out [_ Bound].
      exact (False_rect _ (Nat.nlt_0_r i Bound)).
    - apply Earlier. apply Nat.lt_0_succ. }
  exact (from_base x base m count last j pc v g k s t Obs Grow Prefix Event).
Qed.

(** The earlier-call premise is empty for queues with at most one row. *)
Definition Calls input m count last user levels base entries mode fe :=
  forall j pc entry v g k s t f,
    j < Z.to_nat (U count) ->
    nth_error (queueOf m (Z.to_nat (U count))) j = Some pc ->
    nth_error entries j = Some entry ->
    at_position (preparedDecls user) pc entry ->
    Prepared input user levels base m count ->
    RowsAt levels base (preparedDecls user) pc ->
    Visit m count last j pc v g k s t ->
    AguaLPendingWorkerOrder.Ordered k v g (vg pc) (heap s) (heap t) f ->
    Correspondence mode fe entry (vg pc) k v levels base (heap s) (heap t) f.

Theorem remaining input m count last user levels base entries mode fe :
  Installed levels base m ->
  (forall j, 0 < j -> j < Z.to_nat (U count) -> Previous m count j) ->
  Calls input m count last user levels base entries mode fe ->
  Remaining input m count last user levels base entries mode fe.
Proof.
  intros GraphsAt BodiesAt Sims j pc e v g k s t f Bound At Found Pos Prep Rows Event Flow.
  split.
  - exact (entry levels base m count last j pc v g k s t GraphsAt
      (fun Positive => BodiesAt j Positive Bound) Event).
  - exact (Sims j pc e v g k s t f Bound At Found Pos Prep Rows Event Flow).
Qed.

End AguaLPendingGraphWalk.
Print Assumptions AguaLPendingGraphWalk.remaining AguaLPendingGraphWalk.prepared_graph.
