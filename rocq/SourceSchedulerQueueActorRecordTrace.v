(** Project the complete ambient queue execution to actual record calls.
    The extracted invocation list is evidence from the resource execution;
    excluding a caller from it preserves that caller's record availability.
    The enclosing source control must establish that exclusion for its
    nextReady/release phases. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallInvocationTrace SourceSchedulerRawRecordTrace
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorExecution SourceSchedulerQueueActorState
 SourceSchedulerQueueActorCallEntry SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorRecordReady
 SourceDeferredCallerLockGrammar SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorRecordTrace.
Section Payload.
Context(V:Type).
Definition records s:=SourceSchedulerRawRecordTrace.records V(SourceSchedulerQueueActorState.shared V s).
Theorem one hash base gate ds jobs s out:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s out->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 exists calls events,SourceInstallInvocationTrace.Runs V(records s)calls events(records out).
Proof.
 intro Run;destruct Run as[s out Actual|s who answer call At Phase|s who answer operation mutex At Allowed Actual];intro Before.
 - destruct(SourceSchedulerQueueActorExecution.one V hash base gate ds jobs s out Actual(proj1 Before)(proj1(proj2 Before)))as(Valid & Quiet & Physical).
   exact(SourceSchedulerRawRecordTrace.history V hash base gate ds jobs _ _ Physical).
 - exists[],[];constructor.
 - exists[],[];constructor.
Qed.
Theorem history hash base gate ds jobs s out:SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 exists calls events,SourceInstallInvocationTrace.Runs V(records s)calls events(records out).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intro Before.
 - exists[],[];constructor.
 - destruct(one hash base gate ds jobs s mid First Before)as(calls & events & Prefix).
   destruct(IH(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s mid First Before))as(rest & suffix & Tail).
   exists(calls++rest),(events++suffix);eapply SourceInstallInvocationTrace.append;[exact Prefix|exact Tail].
Qed.
Theorem available who s calls events out:SourceInstallInvocationTrace.Runs V(records s)calls events(records out)->~In who calls->
 SourceSchedulerQueueActorRecordReady.Ready V who s->SourceSchedulerQueueActorRecordReady.Ready V who out.
Proof. intros Trace Absent Before;eapply SourceInstallInvocationTrace.ready;[exact Trace|exact Absent|exact Before]. Qed.
Theorem initialized hash base gate ds jobs programs out:
 (forall who,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs who))->
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out->
 exists calls events,SourceInstallInvocationTrace.Runs V(records(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs))calls events(records out) /\
 forall who,~In who calls->SourceSchedulerQueueActorRecordReady.Ready V who out.
Proof.
 intros Programs Run;destruct(history hash base gate ds jobs _ out Run(SourceSchedulerQueueActorAmbientExecution.initialized V hash base gate ds jobs programs Programs))as(calls & events & Trace).
 exists calls,events;split;[exact Trace|intros who Absent;eapply available;[exact Trace|exact Absent|apply SourceSchedulerQueueActorRecordReady.initialized]].
Qed.
End Payload.
End SourceSchedulerQueueActorRecordTrace.
Print Assumptions SourceSchedulerQueueActorRecordTrace.initialized.
