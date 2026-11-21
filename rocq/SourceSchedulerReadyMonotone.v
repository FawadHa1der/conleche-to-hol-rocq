(** Once-ready and historical enqueue ownership are monotone through
    the paired scheduler. Pop removes a physical key but retains its
    provenance, including through arbitrary delayed caller resumption. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRoutedState SourceSchedulerReadyRecords SourceSchedulerReadyPrefix
 SourceSchedulerReleaseRouting SourceSchedulerRoutedQueue SourceDeferredRefCalls SourceDeferredTransactionRouting
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry SourceSchedulerRawDeferredFinish
 SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredExecution SourceSchedulerDeferredLock SourceDeferredConcurrentRefs.
Unset Implicit Arguments.
Module SourceSchedulerReadyMonotone.
Section Payload.
Context(V:Type).
Definition Ready(s:SourceSchedulerRoutedState.State V):=SourceSchedulerReadyRecords.ready(SourceSchedulerRoutedState.receipts V s).
Definition Keeps(before after:SourceSchedulerRoutedState.State V):=incl(Ready before)(Ready after) /\ incl(SourceSchedulerRoutedState.queued V before)(SourceSchedulerRoutedState.queued V after).
Lemma same s:Keeps s s.
Proof. split;intros key Member;exact Member. Qed.
Lemma trans s mid out:Keeps s mid->Keeps mid out->Keeps s out.
Proof. intros[Ready1 Queue1][Ready2 Queue2];split;intros key Member;[apply Ready2;apply Ready1|apply Queue2;apply Queue1];exact Member. Qed.
Theorem advanced s event receipt out destination:Keeps s(SourceSchedulerRoutedState.advance V s event receipt out destination).
Proof.
 split.
 - unfold Ready;cbn[SourceSchedulerRoutedState.advance SourceSchedulerRoutedState.receipts];rewrite SourceSchedulerReadyPrefix.ready_append;intros key Member;apply in_or_app;left;exact Member.
 - intros key Member;exact Member.
Qed.
Theorem enqueued caller owner kept records s out:SourceDeferredTransactionRouting.enqueue V caller owner kept records s=Some out->Keeps s out.
Proof.
 unfold SourceDeferredTransactionRouting.enqueue;destruct(SourceDeferredRefCalls.enqueue caller records(SourceSchedulerRoutedState.refs V s));[|discriminate].
 intro Run;injection Run as Out;subst out;split;intros key Member;[exact Member|cbn[SourceSchedulerRoutedState.queue_update SourceSchedulerRoutedState.queued];apply in_or_app;right;exact Member].
Qed.
Theorem popped caller s out reply:SourceSchedulerRoutedQueue.pop V caller s=Some(out,reply)->Keeps s out.
Proof.
 unfold SourceSchedulerRoutedQueue.pop;destruct(SourceDeferredRefCalls.pop caller(SourceSchedulerRoutedState.refs V s))as[[refs result]|];[|discriminate].
 intro Run;injection Run as Out Reply;subst out reply;split;intros key Member;exact Member.
Qed.
Theorem enqueue_started who kept records s out:SourceSchedulerRawDeferredEntry.enqueue V who kept records s=Some out->Keeps(SourceSchedulerRawDeferredState.routing V s)(SourceSchedulerRawDeferredState.routing V out).
Proof.
 unfold SourceSchedulerRawDeferredEntry.enqueue;destruct(SourceDeferredTransactionRouting.enqueue V who who kept records(SourceSchedulerRawDeferredState.routing V s))as[next|]eqn:Call;[|discriminate].
 intro Run;injection Run as Out;subst out;cbn[SourceSchedulerRawDeferredState.routing];eapply enqueued;exact Call.
Qed.
Theorem pop_started who s out:SourceSchedulerRawDeferredEntry.pop V who s=Some out->Keeps(SourceSchedulerRawDeferredState.routing V s)(SourceSchedulerRawDeferredState.routing V out).
Proof.
 unfold SourceSchedulerRawDeferredEntry.pop;destruct(SourceSchedulerRoutedQueue.pop V who(SourceSchedulerRawDeferredState.routing V s))as[[next reply]|]eqn:Call;[|discriminate].
 intro Run;injection Run as Out;subst out;cbn[SourceSchedulerRawDeferredState.routing];eapply popped;exact Call.
Qed.
Theorem finished who s out:SourceSchedulerRawDeferredFinish.finish V who s=Some out->Keeps(SourceSchedulerRawDeferredState.routing V s)(SourceSchedulerRawDeferredState.routing V out).
Proof.
 unfold SourceSchedulerRawDeferredFinish.finish;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)));[|discriminate].
 intro Run;injection Run as Out;subst out;apply same.
Qed.
Theorem one hash base gate ds jobs s out:SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out->Keeps(SourceSchedulerRawDeferredState.routing V s)(SourceSchedulerRawDeferredState.routing V out).
Proof.
 intro Run;destruct Run as[s event receipt out destination Actual|s who|s who kept records out Idle Own Layout Call|s who out Idle Own Call|s next Actual|s who tx out Busy Call].
 - apply advanced.
 - split;intros key Member;exact Member.
 - eapply enqueue_started;exact Call.
 - eapply pop_started;exact Call.
 - apply same.
 - eapply finished;exact Call.
Qed.
Theorem history hash base gate ds jobs s out:SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out->Keeps(SourceSchedulerRawDeferredState.routing V s)(SourceSchedulerRawDeferredState.routing V out).
Proof. intro Run;induction Run;[apply same|eapply trans;[eapply one;exact H|exact IHRun]]. Qed.
End Payload.
End SourceSchedulerReadyMonotone.
Print Assumptions SourceSchedulerReadyMonotone.history.
