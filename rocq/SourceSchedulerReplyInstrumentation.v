(** Total reply-mailbox instrumentation of every integrated scheduler
    transition. All underlying reference states and histories agree;
    no extra condition is placed on executable scheduler transitions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePublicationScheduler SourceSchedulerCursorCallsite
 SourceSchedulerCallsiteState SourceSchedulerLabelledRef SourceSchedulerReplyMailbox
 SourceSchedulerReplySteps SourceSchedulerReplyMirror.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReplyInstrumentation.
Definition counter(V:Type)s:=SourceSchedulerCallsiteState.counter
 (SourceSchedulerCursorCallsite.scheduler(SourcePublicationScheduler.counts V s)).
Definition Same(V:Type)s mailbox:=SourceSchedulerReplyMirror.Same(counter V s)mailbox.
Definition Valid(V:Type)rows n target s:=SourcePublicationScheduler.Valid V rows s /\
 SourceSchedulerCursorCallsite.Valid n target(SourcePublicationScheduler.counts V s).
Theorem step_counter(V:Type)rows n target s event out:Valid V rows n target s->
 SourcePublicationScheduler.Step V rows n target s event out->
 Valid V rows n target out /\
 SourceSchedulerLabelledRef.Runs(counter V s)(SourceSchedulerCallsiteState.emit event[])(counter V out).
Proof.
 intros[Program Cursor]Run.
 destruct(SourcePublicationScheduler.one V rows n target s event out Program Run)as[After Trace].
 destruct(SourceSchedulerCursorCallsite.projection n target _ _ _ Trace Cursor)as[CursorAfter CounterTrace].
 split;[split;assumption|unfold counter;exact(SourceSchedulerCallsiteState.projection target _ _ _ CounterTrace)].
Qed.
Theorem lift(V:Type)rows n target s mailbox event out:Valid V rows n target s->Same V s mailbox->
 SourcePublicationScheduler.Step V rows n target s event out->exists next,
 Valid V rows n target out /\
 SourceSchedulerReplySteps.Runs mailbox(SourceSchedulerCallsiteState.emit event[])[]next /\ Same V out next.
Proof.
 intros Before Mirror Run;destruct(step_counter V rows n target s event out Before Run)as[After Trace].
 destruct(SourceSchedulerReplyMirror.history(counter V s)mailbox _ (counter V out)Trace Mirror)as[next[Mail MirrorOut]].
 exists next;split;[exact After|split;assumption].
Qed.
Theorem delivery(V:Type)s mailbox owner next key ready:Same V s mailbox->
 SourceSchedulerReplyMailbox.take owner mailbox=Some(next,(key,ready))->Same V s next.
Proof. intros Before Take;eapply SourceSchedulerReplyMirror.delivery;[exact Before|exact Take]. Qed.
Theorem initialized(V:Type)rows n target count:Valid V rows n target(SourcePublicationScheduler.initial V rows count) /\
 Same V(SourcePublicationScheduler.initial V rows count)(SourceSchedulerReplyMailbox.initial count).
Proof.
 split;[split;[apply SourcePublicationScheduler.initialized|apply SourceSchedulerCursorCallsite.initialized]|reflexivity].
Qed.
End SourceSchedulerReplyInstrumentation.
Print Assumptions SourceSchedulerReplyInstrumentation.lift.
