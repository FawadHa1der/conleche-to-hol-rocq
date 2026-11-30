(** Cursor and counter operations retain the queue caller's return and
    free phase. Cursor-only paths also preserve counter availability. *)
From ConLeche Require Import SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorReleaseEntry SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCursorFrames.
Module T:=SourceSchedulerQueueActorCursorTicks.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module AS:=SourceSchedulerQueueActorState.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Section Payload.
Context(V:Type).
Theorem free who s out:CT.Physical V s out->AC.Free V who s->AC.Free V who out.
Proof.
 intros[Raw Tx]Before;unfold AC.Free,SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex in *.
 rewrite Raw;exact Before.
Qed.
Theorem returned who answer s out:CT.Locals V s out->AS.actors V s who=AS.Ready(SourceDeferredCallerProgram.Return answer)->
 AS.actors V out who=AS.Ready(SourceDeferredCallerProgram.Return answer).
Proof. intros Locals At;rewrite Locals;exact At. Qed.
Theorem ready who s out:T.Stable V s out->RE.Ready V who s->RE.Ready V who out.
Proof. intros[Counts Rest]Ready key cell At;apply Ready with(key:=key);rewrite<-Counts;exact At. Qed.
End Payload.
End SourceSchedulerQueueActorCursorFrames.
Print Assumptions SourceSchedulerQueueActorCursorFrames.ready.
