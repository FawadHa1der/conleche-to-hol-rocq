(** Completed waitDone also preserves the installer-side eligibility
    needed for its dependency-release continuation after this interleaving. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources SourceParallelWaitReadObservers
 SourceParallelWaitFinish SourceParallelWaitFinishObservers SourceParallelWaitIteration SourceParallelInstallTiming
 SourceCommitMutexCalls SourceCommitSignalMutex SourceSchedulerDonePackets SourceSchedulerQueueActorDoneRead
 SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorRecordReady SourceTypedRefProtocol SourceTypedRefGetCall.
Unset Implicit Arguments.
Module SourceParallelWaitCompletedObservers.
Definition Frame who s out:=
 SourceSchedulerQueueActorCursorTicks.Stable SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 (forall observer,SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet observer(SourceParallelInstallBody.scheduler s)->
 SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet observer(SourceParallelInstallBody.scheduler out)) /\
 (forall observer,SourceTypedRefGetCall.Available nat unit observer(SourceParallelInstallBody.waiting s)->
 SourceTypedRefGetCall.Available nat unit observer(SourceParallelInstallBody.waiting out)) /\
 (forall observer,observer<>who->SourceCommitSignalMutex.Free observer(SourceParallelInstallBody.mutex s)->
 SourceCommitSignalMutex.Free observer(SourceParallelInstallBody.mutex out)).
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key packet s countersBefore counterValue t0 t1:
 SourceParallelWaitResources.Ready ds hash base gate jobs who s->SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex s)->
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler s)->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit who countersBefore->
 SourceParallelInstallTiming.Clock t1->exists out countersAfter,
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s countersBefore t0 t1 out countersAfter(SourceParallelWaitIteration.Returned packet) /\
 SourceParallelInstallBody.Resources ds hash base gate jobs who out /\ Frame who s out /\
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler out) /\
 SourceTypedRefGetCall.Available(list nat)unit who countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Ready Held Packet CounterGood CounterReady Clock.
 destruct(SourceParallelWaitReadObservers.complete ds hash base gate jobs who key s Ready)
 as(observed & answer & Read & Actual & ObservedReady & Promises & Waiting & Mutex & Cursor & Stable & Records).
 destruct(SourceSchedulerQueueActorDoneRead.actual SourceParallelInstallBody.Packet who key packet _ _ answer Packet Actual)as[Answer ObservedPacket];subst answer.
 assert(ObservedHeld:SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex observed))by(rewrite Mutex;exact Held).
 destruct(SourceParallelWaitFinish.complete ds hash base gate jobs who observed countersBefore counterValue t0 t1 ObservedReady ObservedHeld CounterGood CounterReady Clock)
 as(out & countersAfter & Finished & Resources & Reset & Available & Good).
 destruct(SourceParallelWaitFinishObservers.actual who observed countersBefore t0 t1 out countersAfter Finished)as[WaitObservers MutexObservers].
 pose proof Finished as Details;destruct Details as(resetEvents & old & counterEvents & value & Unlock & Swap & ClockRead & Modified & SamePromises & SameScheduler).
 exists out,countersAfter;split.
 - exists observed,(Some packet);split;[exact Read|split;[exact Actual|split;[exact Promises|split;[exact Waiting|split;[exact Mutex|split;[exact Finished|reflexivity]]]]]].
 - split;[exact Resources|split].
   + split;[rewrite SameScheduler;exact Stable|split].
     * intros observer Before;rewrite SameScheduler;apply Records;exact Before.
     * split.
       -- intros observer Before;apply WaitObservers;rewrite Waiting;exact Before.
       -- intros observer Different Before;apply MutexObservers;[exact Different|rewrite Mutex;exact Before].
   + split;[rewrite SameScheduler;exact ObservedPacket|split;assumption].
Qed.
End Program.
End SourceParallelWaitCompletedObservers.
Print Assumptions SourceParallelWaitCompletedObservers.complete.
