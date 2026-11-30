(** A genuine wake and the wait continuation. Notification executes the
    actual shared mutex operation; only a reacquiring caller can resume.
    Both segments preserve the eligibility retained by nextReady. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerNextReadySegment SourceSchedulerQueueActorIdleResumeFramed
 SourceSchedulerQueueActorNotifyAllFramed SourceSchedulerQueueActorPopFree SourceDeferredCallerProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyResume.
Arguments SourceSchedulerNextReadySegment.eligible {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Arguments SourceSchedulerNextReadySegment.block {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Arguments SourceSchedulerNextReadySegment.unowned {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Section Payload.
Context(V:Type).
Theorem resume hash base gate ds jobs who s stop low high:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->
 SourceSchedulerNextReadySegment.MP.phase V who(SourceSchedulerNextReadySegment.AS.shared V s)=SourceSchedulerNextReadySegment.M.Reacquiring->SourceSchedulerNextReadySegment.W.blocks(SourceSchedulerNextReadySegment.CE.cursor V s)who=(low,high)->
 SourceSchedulerNextReadySegment.M.owner(SourceSchedulerNextReadySegment.MP.mutex V(SourceSchedulerNextReadySegment.AS.shared V s))=None->exists out,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s out stop stop(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Reacquiring)(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Stop)[SourceSchedulerNextReadySegment.N.Acquired;SourceSchedulerNextReadySegment.N.Unlocked][] /\ SourceSchedulerNextReadySegment.AC.Free V who out.
Proof.
 intros[Valid Ready Available[answer At]Safe Good StopAvailable]Phase Block Unowned.
 destruct(SourceSchedulerQueueActorIdleResumeFramed.complete V hash base gate ds jobs s who answer Valid At Phase Unowned)
 as[out[Run[After[OutAt[Free[OutUnowned Frame]]]]]].
 exists out;split;[constructor|exact Free].
 - eapply SourceSchedulerNextReadySegment.AP.history;eassumption.
 - constructor.
 - constructor;[exact After|eapply SourceSchedulerQueueActorPopFree.counter_ready;eassumption|eapply SourceSchedulerQueueActorPopFree.cursor_ready;eassumption|eexists;exact OutAt|exact Safe|exact Good|exact StopAvailable].
 - exact OutUnowned.
 - eapply SourceSchedulerNextReadySegment.I.block_frame;eassumption.
 - eapply SourceSchedulerNextReadySegment.T.two;reflexivity.
 - exact(proj1(proj2 Frame)).
Qed.
Theorem notify_all hash base gate ds jobs who s stop low high notifier answer:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->
 SourceSchedulerNextReadySegment.MP.phase V who(SourceSchedulerNextReadySegment.AS.shared V s)=SourceSchedulerNextReadySegment.M.Sleeping->SourceSchedulerNextReadySegment.W.blocks(SourceSchedulerNextReadySegment.CE.cursor V s)who=(low,high)->
 SourceSchedulerNextReadySegment.M.owner(SourceSchedulerNextReadySegment.MP.mutex V(SourceSchedulerNextReadySegment.AS.shared V s))=None->
 SourceSchedulerNextReadySegment.AS.actors V s notifier=SourceSchedulerNextReadySegment.AS.Ready(SourceDeferredCallerProgram.Return answer)->SourceSchedulerNextReadySegment.AC.Free V notifier s->exists out,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s out stop stop(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Sleeping)(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Reacquiring)[SourceSchedulerNextReadySegment.N.Woken][] /\ SourceSchedulerNextReadySegment.MP.phase V who(SourceSchedulerNextReadySegment.AS.shared V out)=SourceSchedulerNextReadySegment.M.Reacquiring.
Proof.
 intros[Valid Ready Available[old At]Safe Good StopAvailable]Sleeping Block Unowned NotifierAt NotifierFree.
 destruct(SourceSchedulerQueueActorNotifyAllFramed.complete V hash base gate ds jobs s notifier answer Valid NotifierAt NotifierFree)
 as[out[Step[After[Free[Owner[Locals[Phases[Wake Frame]]]]]]]].
 exists out;split;[constructor|apply Wake;exact Sleeping].
 - eapply SourceSchedulerNextReadySegment.AP.one;eassumption.
 - constructor.
 - constructor;[exact After|eapply SourceSchedulerQueueActorPopFree.counter_ready;eassumption|eapply SourceSchedulerQueueActorPopFree.cursor_ready;eassumption|exists old;rewrite Locals;exact At|exact Safe|exact Good|exact StopAvailable].
 - rewrite Owner;exact Unowned.
 - eapply SourceSchedulerNextReadySegment.I.block_frame;eassumption.
 - apply SourceSchedulerNextReadySegment.T.one;reflexivity.
 - exact(proj1(proj2 Frame)).
Qed.
Theorem notified_resume hash base gate ds jobs who s stop low high notifier answer:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->
 SourceSchedulerNextReadySegment.MP.phase V who(SourceSchedulerNextReadySegment.AS.shared V s)=SourceSchedulerNextReadySegment.M.Sleeping->SourceSchedulerNextReadySegment.W.blocks(SourceSchedulerNextReadySegment.CE.cursor V s)who=(low,high)->
 SourceSchedulerNextReadySegment.M.owner(SourceSchedulerNextReadySegment.MP.mutex V(SourceSchedulerNextReadySegment.AS.shared V s))=None->
 SourceSchedulerNextReadySegment.AS.actors V s notifier=SourceSchedulerNextReadySegment.AS.Ready(SourceDeferredCallerProgram.Return answer)->SourceSchedulerNextReadySegment.AC.Free V notifier s->exists out,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s out stop stop(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Sleeping)(SourceSchedulerNextReadySegment.N.mkState low high SourceSchedulerNextReadySegment.N.Stop)[SourceSchedulerNextReadySegment.N.Woken;SourceSchedulerNextReadySegment.N.Acquired;SourceSchedulerNextReadySegment.N.Unlocked][] /\ SourceSchedulerNextReadySegment.AC.Free V who out.
Proof.
 intros Eligible Sleeping Block Unowned NotifierAt NotifierFree.
 destruct(notify_all hash base gate ds jobs who s stop low high notifier answer Eligible Sleeping Block Unowned NotifierAt NotifierFree)as[mid[First Wake]].
 destruct(resume hash base gate ds jobs who mid stop low high(SourceSchedulerNextReadySegment.eligible First)Wake(SourceSchedulerNextReadySegment.block First)(SourceSchedulerNextReadySegment.unowned First))as[out[Second Free]].
 exists out;split;[eapply SourceSchedulerNextReadySegment.append with(control1:=[SourceSchedulerNextReadySegment.N.Woken])(control2:=[SourceSchedulerNextReadySegment.N.Acquired;SourceSchedulerNextReadySegment.N.Unlocked])(events1:=[])(events2:=[]);[exact First|exact Second]|exact Free].
Qed.
End Payload.
End SourceSchedulerNextReadyResume.
Print Assumptions SourceSchedulerNextReadyResume.notified_resume.
