(** Actual shared counter cells inherit physical reference well-formedness
    from scheduler initialization, through the proven per-index projection
    and the exact mailbox/reference mirror. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls
 SourceSchedulerCounterTickProgress SourceSchedulerGlobalState SourceSchedulerGlobalSteps
 SourceSchedulerGlobalProjection SourceSchedulerGlobalPreservation SourceSchedulerGlobalReady
 SourceSchedulerDeliveredExecution SourceSchedulerReplyHistory SourceSchedulerCountHistory
 SourceSchedulerReplyMirror SourceSchedulerReplyMailbox SourceSchedulerLabelledRef
 SourceDependencyGraph SourceInstallDependencyCounts.
Unset Implicit Arguments.
Module SourceSchedulerReachableCounter.
Section Payload.
Context(V:Type).
Theorem good hash base gate ds jobs events receipts s key cell:
 SourceSchedulerGlobalSteps.Runs V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(SourceSchedulerGlobalReady.initial V hash base gate ds jobs)events receipts s->
 nth_error(SourceSchedulerGlobalState.counts V s)key=Some cell->SourceSchedulerCounterCells.Valid cell /\ exists value,SourceTypedRefProtocol.Good value(SourceSchedulerCounterTickProgress.reference cell).
Proof.
 intros Run At.
 pose proof(SourceSchedulerGlobalPreservation.history V _ _ _ _ _ _ Run(SourceSchedulerGlobalReady.initialized V hash base gate ds jobs))as Valid.
 pose proof(SourceSchedulerCounterArrayCalls.member _ key cell(proj1(proj2(proj2 Valid)))At)as CellValid.
 assert(Inside:key<length ds).
 { rewrite<-(proj2(proj2(proj2 Valid)));apply nth_error_Some;rewrite At;discriminate. }
 destruct(SourceSchedulerGlobalState.initial_projection V(SourceDependencyGraph.run hash base gate ds jobs)(SourceSchedulerGlobalReady.values hash base gate ds)key
  (SourceInstallDependencyCounts.value hash base gate ds key)(SourceSchedulerGlobalReady.values_at hash base gate ds key Inside))as[initial[Initial InitialView]].
 destruct(SourceSchedulerGlobalProjection.history V _ _ key _ _ _ _ Run(SourceSchedulerGlobalReady.initialized V hash base gate ds jobs)initial Initial)as[after[After Trace]].
 assert(Equal:after=cell)by congruence;subst after.
 unfold SourceSchedulerGlobalReady.initial in Trace;rewrite InitialView in Trace.
 destruct(SourceSchedulerDeliveredExecution.projection V _ _ _ _ _ _ _ Trace(SourceSchedulerDeliveredExecution.initialized V _ _ _ _))as[Last[Program Mail]].
 destruct(SourceSchedulerReplyHistory.initialized _ _ _ _ Mail)as[MailValid[Actual Rest]].
 pose proof(proj1(SourceSchedulerCountHistory.initialized _ _ _ Actual))as Good.
 split;[exact CellValid|eexists;unfold SourceSchedulerCounterTickProgress.reference;rewrite(proj1 CellValid);exact Good].
Qed.
End Payload.
End SourceSchedulerReachableCounter.
Print Assumptions SourceSchedulerReachableCounter.good.
