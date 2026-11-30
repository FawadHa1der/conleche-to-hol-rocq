(** Every actual shared scheduler step projects to real indexed record
    operations or leaves the complete record array unchanged. Queue,
    mutex, cursor and counter operations cannot invent record invocations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallInvocationTrace SourceInstallPublicationArray SourceSchedulerGlobalState
 SourceSchedulerGlobalSteps SourceSchedulerRawDeferredExecution SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry
 SourceSchedulerRawDeferredFinish SourceSchedulerRawDeferredInterleave SourceSchedulerRoutedState SourceSchedulerRoutedQueue
 SourceSchedulerReleaseRouting SourceDeferredTransactionRouting SourceDeferredRefCalls SourceSchedulerDeferredLock SourceDeferredConcurrentRefs.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerRawRecordTrace.
Section Payload.
Context(V:Type).
Definition records s:=SourceSchedulerGlobalState.records V(SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V s)).
Theorem enqueued s who kept values out:SourceSchedulerRawDeferredEntry.enqueue V who kept values s=Some out->records out=records s.
Proof.
 unfold SourceSchedulerRawDeferredEntry.enqueue,SourceDeferredTransactionRouting.enqueue.
 destruct(SourceDeferredRefCalls.enqueue who values(SourceSchedulerRoutedState.refs V(SourceSchedulerRawDeferredState.routing V s)));[|discriminate].
 intro Call;injection Call as Equal;subst out;reflexivity.
Qed.
Theorem popped s who out:SourceSchedulerRawDeferredEntry.pop V who s=Some out->records out=records s.
Proof.
 unfold SourceSchedulerRawDeferredEntry.pop,SourceSchedulerRoutedQueue.pop.
 destruct(SourceDeferredRefCalls.pop who(SourceSchedulerRoutedState.refs V(SourceSchedulerRawDeferredState.routing V s)))as[[refs answer]|];[|discriminate].
 intro Call;injection Call as Equal;subst out;reflexivity.
Qed.
Theorem finished s who out:SourceSchedulerRawDeferredFinish.finish V who s=Some out->records out=records s.
Proof.
 unfold SourceSchedulerRawDeferredFinish.finish;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)));[|discriminate].
 intro Call;injection Call as Equal;subst out;reflexivity.
Qed.
Theorem one hash base gate ds jobs s out:SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out->
 records out=records s \/ exists event,SourceInstallPublicationArray.Step V(records s)event(records out).
Proof.
 intro Run;destruct Run as[s event receipt out destination One|s who|s who kept values out Idle Own Layout Call|s who out Idle Own Call|s next Body|s who tx out Busy Call].
 - unfold records;cbn[SourceSchedulerRawDeferredInterleave.route SourceSchedulerRawDeferredState.routing SourceSchedulerRoutedState.advance SourceSchedulerRoutedState.scheduler].
   destruct One;try(left;reflexivity);right;eexists;eassumption.
 - left;reflexivity.
 - left;eapply enqueued;exact Call.
 - left;eapply popped;exact Call.
 - left;reflexivity.
 - left;eapply finished;exact Call.
Qed.
Theorem history hash base gate ds jobs s out:SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out->
 exists calls events,SourceInstallInvocationTrace.Runs V(records s)calls events(records out).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH].
 - exists[],[];constructor.
 - destruct IH as(calls & events & Following).
   destruct(one hash base gate ds jobs s mid First)as[Same|(event & Actual)].
   + exists calls,events;rewrite<-Same;exact Following.
   + destruct(SourceInstallInvocationTrace.project V(records s)event(records mid)Actual)as[invoked Trace].
     exists(invoked++calls),(event::events);eapply SourceInstallInvocationTrace.more;[exact Trace|exact Following].
Qed.
End Payload.
End SourceSchedulerRawRecordTrace.
Print Assumptions SourceSchedulerRawRecordTrace.history.
