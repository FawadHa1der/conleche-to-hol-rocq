(** A source pending failure has a matching successful check_pending
    visit, with the actual infer, whnf, guard and comparison calls.
    Graph growth and local correspondence cannot both hold at that visit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax CachedState CachedPending
  X64Words AguaL AguaLIwReset AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPreparedSourceRows AguaLPendingDriver AguaLPendingPhaseB
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingReady AguaLPendingRichQueue
  AguaLPendingVisits AguaLPendingLevelMemo AguaLPendingLqReset
  AguaLPendingReadbackGrowth AguaLPendingWorkerOrder AguaLPendingWorkerMatch
  AguaLPendingWorkerFailure AguaLPendingBoundCalls AguaLPendingFrontend AguaLPendingLinked.
Import ListNotations X64Words AguaL AguaLIwReset AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPreparedSourceRows AguaLPendingDriver AguaLPendingPhaseB
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingReady AguaLPendingRichQueue
  AguaLPendingVisits AguaLPendingLevelMemo AguaLPendingLqReset
  AguaLPendingReadbackGrowth AguaLPendingWorkerOrder AguaLPendingWorkerMatch.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingFailedVisit.

Local Opaque preparedDecls U W queueOf CachedPending.walk decPend iwResetMemory.

Definition Failed input pins m count last user levels base entries mode fe error :=
  exists j pc entry reason v g k s t f,
    AguaLPendingWorkerFailure.First mode fe entries j entry reason /\
    error = CachedPending.CheckFailure reason (CachedPending.position entry) /\
    j < Z.to_nat (U count) /\
    nth_error (queueOf m (Z.to_nat (U count))) j = Some pc /\
    at_position (preparedDecls user) pc entry /\
    RowsAt levels base (preparedDecls user) pc /\
    Visit m count last j pc v g k s t /\
    AguaLPendingWorkerOrder.Ordered k v g (vg pc) (heap s) (heap t) f /\
    Handoff input pins m count /\
    (forall later, Extends levels base later (heap s) ->
       ~ AguaLPendingBoundCalls.Simulation mode fe entry (vg pc) k v levels base (heap s) (heap t) f).

(** Keep the empty-state rewrite separate from the concrete worker
    certificate. No evaluator or worker call is unfolded at this cut. *)
Local Opaque CachedPending.check CachedState.empty.
Lemma fresh_conflict mode fe entries j entry reason :
  AguaLPendingWorkerFailure.First mode fe entries j entry reason ->
  CachedPending.fresh mode fe entry = inr tt -> False.
Proof.
  intros First Done. unfold CachedPending.fresh in Done.
  rewrite (proj2 (proj2 First)) in Done. discriminate Done.
Qed.

Lemma conflict input pins user mode fe levels base m count last j pc entry v g k s t f :
  physicalLevelView base (pinned base) = Some NodeZero ->
  Handoff input pins m count -> j < Z.to_nat (U count) ->
  Prepared input user levels base m count ->
  RowsAt levels base (preparedDecls user) pc -> at_position (preparedDecls user) pc entry ->
  Visit m count last j pc v g k s t ->
  AguaLPendingWorkerOrder.Ordered k v g (vg pc) (heap s) (heap t) f ->
  (CachedPending.fresh mode fe entry = inr tt -> False) ->
  forall later, Extends levels base later (heap s) ->
    ~ AguaLPendingBoundCalls.Simulation mode fe entry (vg pc) k v levels base (heap s) (heap t) f.
Proof.
  intros Pin Hand Inside Ready Rows Position Event FlowAt Reject later Growth Simulation.
  apply Reject. exact (AguaLPendingWorkerMatch.visit input pins user mode fe levels base
    m count last j pc entry v g k s t later f Pin Hand Inside Ready Rows Position Event FlowAt
    Growth (AguaLPendingBoundCalls.matched input user levels base m count pc entry mode fe k v
      (heap s) (heap t) f Ready Position Simulation)).
Qed.

Theorem locate input pins m count last user levels base entries mode fe error :
  (Z.of_nat (List.length input) < halfModulus)%Z ->
  Handoff input pins m count -> PendingRun m count last ->
  Prepared input user levels base m count ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries ->
  CachedPending.walk mode fe entries = inl error ->
  Failed input pins m count last user levels base entries mode fe error.
Proof.
  intros Small Hand Run Ready Pin [Len Align] Stop.
  destruct (AguaLPendingWorkerFailure.locate _ _ _ _ Stop)
    as (j & entry & reason & First & Err).
  pose proof (proj1 First) as Found.
  destruct (AguaLPendingLinked.handoff _ _ _ _
    (AguaLPendingFrontend.ordered_handoff _ _ _ _ Small Hand) Hand)
    as (_ & _ & [_ Decode _] & _).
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
  exists j,(nth j (queueOf m (Z.to_nat (U count))) defaultPending),entry,reason,v,g,k,s,t,f.
  split; [exact First|]. split; [exact Err|]. split; [exact Inside|]. split; [exact At|].
  split; [exact Position|]. split; [exact Rows|]. split; [exact Event|]. split; [exact FlowAt|].
  split; [exact Hand|].
  exact (conflict input pins user mode fe levels base m count last j
    (nth j (queueOf m (Z.to_nat (U count))) defaultPending) entry v g k s t f
    Pin Hand Inside Ready Rows Position Event FlowAt
    (fresh_conflict mode fe entries j entry reason First)).
Qed.

Theorem report input pins m count last user levels base entries mode fe error :
  Failed input pins m count last user levels base entries mode fe error ->
  CachedPending.walk mode fe entries = inl error.
Proof.
  intros (j & pc & entry & reason & v & g & k & s & t & f & First & -> & _).
  exact (AguaLPendingWorkerFailure.report _ _ _ _ _ _ First).
Qed.
End AguaLPendingFailedVisit.
