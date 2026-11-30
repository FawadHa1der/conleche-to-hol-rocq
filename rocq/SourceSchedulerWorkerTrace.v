(** Embed the exact nextReady control history at its workerLoop call
    site. Returned none finishes the worker; a returned key enters the
    actual tryTake call site. Sleeping/retry states remain inside the call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerWorkerControl SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerWorkerTrace.
Section Timing.
Context(T:Type).
Inductive Runs(n:nat):SourceSchedulerWorkerControl.State T->list(SourceSchedulerWorkerControl.Event T)->SourceSchedulerWorkerControl.State T->Prop:=
 |done:forall s,Runs n s[]s
 |more:forall s event mid events out,SourceSchedulerWorkerControl.advance T n s event=Some mid->Runs n mid events out->Runs n s(event::events)out.
Theorem append n s first mid second out:Runs n s first mid->Runs n mid second out->Runs n s(first++second)out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem ready n timing before events after:SourceSchedulerNextReadyTrace.Runs n before events after->
 Runs n(SourceSchedulerWorkerControl.after_ready T timing before)(map(SourceSchedulerWorkerControl.ReadyEvent T)events)(SourceSchedulerWorkerControl.after_ready T timing after).
Proof.
 intro Run;induction Run;[constructor|cbn[map];eapply more;[eapply SourceSchedulerWorkerControl.ready_step;exact H|exact IHRun]].
Qed.
Theorem start n timing low high events after:
 SourceSchedulerNextReadyTrace.Runs n(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)events after->
 Runs n(SourceSchedulerWorkerControl.mkState T timing None low high SourceSchedulerWorkerControl.Choose)
 (SourceSchedulerWorkerControl.Selected T::map(SourceSchedulerWorkerControl.ReadyEvent T)events)(SourceSchedulerWorkerControl.after_ready T timing after).
Proof. intro Run;eapply more;[apply SourceSchedulerWorkerControl.no_continuation|apply ready;exact Run]. Qed.
Theorem continuation n timing key low high:
 Runs n(SourceSchedulerWorkerControl.mkState T timing(Some key)low high SourceSchedulerWorkerControl.Choose)
 [SourceSchedulerWorkerControl.Selected T](SourceSchedulerWorkerControl.mkState T timing(Some key)low high(SourceSchedulerWorkerControl.Take key)).
Proof. eapply more;[apply SourceSchedulerWorkerControl.continuation|constructor]. Qed.
End Timing.
End SourceSchedulerWorkerTrace.
Print Assumptions SourceSchedulerWorkerTrace.start.
