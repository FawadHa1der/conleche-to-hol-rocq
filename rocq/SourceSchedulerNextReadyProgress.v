(** Initial eligibility is derived from the real scheduler arrays.
    Every recursive retry endpoint can execute another finite iteration
    while retaining the accumulated actual and source histories. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerNextReadyInitial SourceSchedulerNextReadySegment SourceSchedulerNextReadyIteration SourceSchedulerNextReadyControl SourceTypedRefProtocol SourceSchedulerStopReference.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyProgress.
Arguments SourceSchedulerNextReadySegment.eligible {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Arguments SourceSchedulerNextReadySegment.block {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Arguments SourceSchedulerNextReadySegment.unowned {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Section Payload.
Context(V:Type).
Theorem eligible hash base gate ds jobs who:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who(SourceSchedulerNextReadyInitial.initial V hash base gate ds jobs)(SourceTypedRefProtocol.initial false).
Proof.
 constructor.
 - apply SourceSchedulerNextReadyInitial.initialized.
 - apply SourceSchedulerNextReadyInitial.counters.
 - apply SourceSchedulerNextReadyInitial.cursor.
 - exists None;reflexivity.
 - apply SourceSchedulerStopReference.initial_safe.
 - exists false;apply SourceTypedRefProtocol.initial_good.
 - left;reflexivity.
Qed.
Local Opaque SourceSchedulerNextReadyInitial.initial.
Theorem initial hash base gate ds jobs who:exists out stopOut choice control events,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who(SourceSchedulerNextReadyInitial.initial V hash base gate ds jobs)out(SourceTypedRefProtocol.initial false)stopOut(SourceSchedulerNextReadyControl.mkState 0 0 SourceSchedulerNextReadyControl.Stop)choice control events /\ SourceSchedulerNextReadySegment.Endpoint V who choice out.
Proof.
 exact(SourceSchedulerNextReadyIteration.complete V hash base gate ds jobs who(SourceSchedulerNextReadyInitial.initial V hash base gate ds jobs)(SourceTypedRefProtocol.initial false)0 0
   (eligible hash base gate ds jobs who)(SourceSchedulerNextReadyInitial.free V hash base gate ds jobs who)(SourceSchedulerNextReadyInitial.block V hash base gate ds jobs who)(SourceSchedulerNextReadyInitial.mutex_free V hash base gate ds jobs)).
Qed.
Theorem retry hash base gate ds jobs who s mid stop stopMid begin low high control events:
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s mid stop stopMid begin(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)control events->
 SourceSchedulerNextReadySegment.Endpoint V who(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)mid->exists out stopOut choice more moreEvents,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s out stop stopOut begin choice(control++more)(events++moreEvents) /\ SourceSchedulerNextReadySegment.Endpoint V who choice out.
Proof.
 intros Prefix Free.
 destruct(SourceSchedulerNextReadyIteration.complete V hash base gate ds jobs who mid stopMid low high(SourceSchedulerNextReadySegment.eligible Prefix)Free(SourceSchedulerNextReadySegment.block Prefix)(SourceSchedulerNextReadySegment.unowned Prefix))
 as[out[stopOut[choice[more[moreEvents[Next End]]]]]].
 exists out,stopOut,choice,more,moreEvents;split;[eapply SourceSchedulerNextReadySegment.append;[exact Prefix|exact Next]|exact End].
Qed.
End Payload.
End SourceSchedulerNextReadyProgress.
Print Assumptions SourceSchedulerNextReadyProgress.initial.
Print Assumptions SourceSchedulerNextReadyProgress.retry.
