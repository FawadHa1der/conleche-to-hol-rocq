(** Owner-selected strengthening of SourceSchedulerQueueActorLockProgress.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** A source lock request and acquisition are selected actor commands in
    simultaneous execution. Eligibility comes from the actor's checked
    protocol; a free physical mutex supplies the acquisition path. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCommands SourceSchedulerQueueActorPaths SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorMutexExecution SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps
 SourceSchedulerDeferredLockCaller SourceSchedulerLockFramedProgress SourceSchedulerDeferredLockedEntry
 SourceSchedulerDeferredActions SourceSchedulerRawDeferredState SourceSchedulerFramedEntry
 SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredCallerProgram SourceDeferredCallerLockGrammar.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueLock.
Section Payload.
Context(V:Type)(who:nat).
Theorem complete hash base gate ds jobs s next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerQueueActorState.caller V who s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Lock next)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready next /\
 SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V out)=None /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=Some who /\
 SourceSchedulerFramedEntry.refs V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\ SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s) /\
 (forall observer,observer<>who->SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer).
Proof.
 intros Valid Quiet Protocol At Free;unfold SourceSchedulerQueueActorState.caller in Protocol;rewrite At in Protocol.
 pose proof(SourceSchedulerQueueActorMutexProtocol.lock_free next _ Protocol)as Available.
 set(requested:=SourceSchedulerMutex.local(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))who SourceSchedulerMutex.Acquiring).
 set(middle:=SourceSchedulerDeferredActions.sync V(SourceSchedulerQueueActorState.shared V s)requested).
 set(claimed:=SourceSchedulerMutex.claim requested who).
 set(sharedout:=SourceSchedulerDeferredActions.sync V middle claimed).
 pose proof(SourceSchedulerLockFramedProgress.request who(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))Available)as Request.
 change(SourceSchedulerMutex.begin who(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=Some requested)in Request.
 assert(Acquire:SourceSchedulerMutex.acquire who(SourceSchedulerQueueActorMutexProtocol.mutex V middle)=Some claimed).
 { change(SourceSchedulerMutex.acquire who requested=Some claimed).
   unfold SourceSchedulerMutex.acquire,requested;cbn[SourceSchedulerMutex.owner SourceSchedulerMutex.local SourceSchedulerMutex.threads];rewrite Free,SourceSchedulerMutex.same;reflexivity. }
 set(first:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Locking V(SourceSchedulerDeferredLockCaller.mkState V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerDeferredLockCaller.Running(SourceDeferredCallerProgram.Lock next))))).
 set(second:=SourceSchedulerQueueActorState.select V who first(SourceSchedulerDeferredCallerState.Locking V(SourceSchedulerDeferredLockCaller.mkState V middle(SourceSchedulerDeferredLockCaller.Waiting next)))).
 set(third:=SourceSchedulerQueueActorState.select V who second(SourceSchedulerDeferredCallerState.Locking V(SourceSchedulerDeferredLockCaller.mkState V sharedout(SourceSchedulerDeferredLockCaller.Running next)))).
 set(out:=SourceSchedulerQueueActorState.select V who third(SourceSchedulerDeferredCallerState.Ready V sharedout next)).
 assert(First:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs s first).
 { apply SourceSchedulerReleaseQueueTrace.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold SourceSchedulerQueueActorState.caller;rewrite At;apply SourceSchedulerDeferredCallerSteps.lock_start.
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 assert(Second:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs first second).
 { apply SourceSchedulerReleaseQueueTrace.command;unfold first;rewrite SourceSchedulerQueueActorState.selected;eapply SourceSchedulerQueueActorCommands.request;[reflexivity|exact Request]. }
 assert(Third:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs second third).
 { apply SourceSchedulerReleaseQueueTrace.command;unfold second;rewrite SourceSchedulerQueueActorState.selected;eapply SourceSchedulerQueueActorCommands.acquire;[reflexivity|exact Acquire]. }
 assert(Fourth:SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs third out).
 { apply SourceSchedulerReleaseQueueTrace.command;apply SourceSchedulerQueueActorCommands.pure.
   - unfold third;rewrite SourceSchedulerQueueActorState.selected;apply SourceSchedulerDeferredCallerSteps.lock_done;reflexivity.
   - rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. }
 assert(Run:SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out).
 { eapply SourceSchedulerReleaseQueueTrace.more;[exact First|eapply SourceSchedulerReleaseQueueTrace.more;[exact Second|eapply SourceSchedulerReleaseQueueTrace.more;[exact Third|eapply SourceSchedulerReleaseQueueTrace.more;[exact Fourth|constructor]]]]. }
 destruct(SourceSchedulerReleaseQueueTrace.history V who hash base gate ds jobs s out Run Valid Quiet)as[After[AfterQuiet Physical]].
 pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 pose proof(SourceSchedulerDeferredActions.requested V hash base gate ds jobs _ who requested Shared Request)as MidValid.
 pose proof(SourceSchedulerDeferredLockedEntry.idle V hash base gate ds jobs middle who claimed MidValid Acquire)as Idle.
 exists out;split;[exact Run|split;[exact After|split;[exact AfterQuiet|split]]].
 - unfold out;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - split;[exact Idle|split;[exact(SourceSchedulerDeferredLockedEntry.acquire_owner who _ claimed Acquire)|split;[split;reflexivity|split;[reflexivity|]]]].
   intros observer Different;unfold out,third,second,first;repeat rewrite SourceSchedulerQueueActorPaths.other by exact Different;reflexivity.
Qed.
End Payload.
End SourceSchedulerReleaseQueueLock.
Print Assumptions SourceSchedulerReleaseQueueLock.complete.
