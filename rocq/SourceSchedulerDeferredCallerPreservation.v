(** The composed literal queue caller preserves the paired scheduler
    invariant and projects both to source call order and to physical raw
    execution. Primitive continuation handoffs are control stutters. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceSchedulerDeferredCallerProjections
 SourceDeferredCallerProgram SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry SourceSchedulerRawDeferredExecution
 SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller SourceSchedulerDeferredLockCaller SourceSchedulerDeferredTailCaller.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerDeferredCallerPreservation.
Section Payload.
Context(V:Type)(who:nat).
Theorem preserved hash base gate ds jobs s out:SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s out->SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs out.
Proof.
 intros Before Run;destruct Run as[s next|s records next|s next|s op next|s next|
 s program At|s program At|s program At|s program At|
 s out Actual|s out Actual|s out Actual|s out Actual|s program event out next Actual|
 s kept records next out Idle Own Layout Call|s next out Idle Own Call];cbn[SourceSchedulerDeferredCallerState.Valid]in *.
 - split;[exact Before|exact I].
 - split;[exact Before|exact I].
 - split;[exact Before|exact I].
 - split;[exact Before|exact I].
 - split;[exact Before|exact I].
 - exact(proj1 Before).
 - exact(proj1 Before).
 - exact(proj1 Before).
 - exact(proj1 Before).
 - eapply SourceSchedulerCountReadCaller.one;[exact Before|exact Actual].
 - eapply SourceSchedulerTreeModifyCaller.one;[exact Before|exact Actual].
 - eapply SourceSchedulerCountModifyCaller.one;[exact Before|exact Actual].
 - eapply SourceSchedulerDeferredLockCaller.one;[exact Before|exact Actual].
 - exact(proj1(SourceSchedulerDeferredTailCaller.one V who hash base gate ds jobs s program event out next Before Actual)).
 - destruct(SourceSchedulerRawDeferredEntry.enqueued V hash base gate ds jobs s who kept records Before Idle Own Layout)as[updated[Actual Valid]].
   rewrite Call in Actual;injection Actual as Equal;subst updated;exact Valid.
 - destruct(SourceSchedulerRawDeferredEntry.popped V hash base gate ds jobs s who Before Idle Own)as[updated[Actual Valid]].
   rewrite Call in Actual;injection Actual as Equal;subst updated;exact Valid.
Qed.
Theorem program hash base gate ds jobs s out:SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s out->exists events,SourceDeferredCallerProgram.Runs(SourceSchedulerDeferredCallerState.view V s)events(SourceSchedulerDeferredCallerState.view V out).
Proof.
 intros Before Run;destruct Run as[s next|s records next|s next|s op next|s next|
 s program At|s program At|s program At|s program At|
 s out Actual|s out Actual|s out Actual|s out Actual|s program event out next Actual|
 s kept records next out Idle Own Layout Call|s next out Idle Own Call].
 - exists[];constructor.
 - exists[];constructor.
 - exists[];constructor.
 - exists[];constructor.
 - exists[];constructor.
 - exists[];cbn[SourceSchedulerDeferredCallerState.view];unfold SourceSchedulerCountReadCaller.view;rewrite At;constructor.
 - exists[];cbn[SourceSchedulerDeferredCallerState.view];unfold SourceSchedulerTreeModifyCaller.view;rewrite At;constructor.
 - exists[];cbn[SourceSchedulerDeferredCallerState.view];unfold SourceSchedulerCountModifyCaller.view;rewrite At;constructor.
 - exists[];cbn[SourceSchedulerDeferredCallerState.view];unfold SourceSchedulerDeferredLockCaller.view;rewrite At;constructor.
 - exact(SourceSchedulerCountReadCaller.control_one V who hash base gate ds jobs s out Actual).
 - exact(SourceSchedulerTreeModifyCaller.control_one V who hash base gate ds jobs s out Actual).
 - exact(SourceSchedulerCountModifyCaller.control_one V who hash base gate ds jobs s out Actual).
 - exact(SourceSchedulerDeferredLockCaller.control_one V who hash base gate ds jobs s out Actual).
 - destruct(SourceSchedulerDeferredTailCaller.one V who hash base gate ds jobs s program event out next Before Actual)as[_[_ Control]].
   exists[event];eapply SourceDeferredCallerProgram.more;[exact Control|constructor].
 - exists[];constructor.
 - exists[];constructor.
Qed.
Theorem physical hash base gate ds jobs s out:SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s out->SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerDeferredCallerState.shared V s)(SourceSchedulerDeferredCallerState.shared V out).
Proof.
 intros Before Run;destruct Run as[s next|s records next|s next|s op next|s next|
 s program At|s program At|s program At|s program At|
 s out Actual|s out Actual|s out Actual|s out Actual|s program event out next Actual|
 s kept records next out Idle Own Layout Call|s next out Idle Own Call].
 - constructor.
 - constructor.
 - constructor.
 - constructor.
 - constructor.
 - constructor.
 - constructor.
 - constructor.
 - constructor.
 - exact(SourceSchedulerCountReadCaller.shared_one V who hash base gate ds jobs s out Actual).
 - exact(SourceSchedulerDeferredCallerProjections.tree V who hash base gate ds jobs s out Actual).
 - exact(SourceSchedulerDeferredCallerProjections.count V who hash base gate ds jobs s out Actual).
 - exact(SourceSchedulerDeferredCallerProjections.lock V who hash base gate ds jobs s out Actual).
 - exact(proj1(proj2(SourceSchedulerDeferredTailCaller.one V who hash base gate ds jobs s program event out next Before Actual))).
 - eapply SourceSchedulerRawDeferredExecution.more;[eapply SourceSchedulerRawDeferredExecution.enqueue;[exact Idle|exact Own|exact Layout|exact Call]|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[eapply SourceSchedulerRawDeferredExecution.pop;[exact Idle|exact Own|exact Call]|constructor].
Qed.
End Payload.
End SourceSchedulerDeferredCallerPreservation.
Print Assumptions SourceSchedulerDeferredCallerPreservation.preserved.
Print Assumptions SourceSchedulerDeferredCallerPreservation.physical.
