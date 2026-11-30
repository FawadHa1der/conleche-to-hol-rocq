(** A concrete sleeping waitDone path executes the installer's actual
    signal, reacquires the released mutex, then reads and returns the
    published packet with the source's final accounting. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitWake SourceParallelWaitMutex
 SourceParallelWaitResources SourceParallelWaitCompleted SourceParallelWaitIteration SourceParallelInstallTiming
 SourceCommitWaitSignal SourceCommitSignalMutex SourceSchedulerMutex SourceSchedulerDonePackets
 SourceTypedRefProtocol SourceTypedRefGetCall SourceSchedulerQueueActorAmbientExecution.
Unset Implicit Arguments.
Module SourceParallelWaitResume.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Run worker reader key packet s countersBefore t0 t1 out countersAfter:=exists signaled locked,
 SourceCommitWaitSignal.Run worker key(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)(SourceParallelInstallBody.waiting signaled)(SourceParallelInstallBody.mutex signaled) /\
 SourceParallelInstallBody.promises signaled=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.scheduler signaled=SourceParallelInstallBody.scheduler s /\
 SourceSchedulerMutex.acquire reader(SourceParallelInstallBody.mutex signaled)=Some(SourceParallelInstallBody.mutex locked) /\
 SourceParallelWaitMutex.Frame signaled locked /\
 SourceParallelWaitIteration.Call ds hash base gate jobs reader key locked countersBefore t0 t1 out countersAfter(SourceParallelWaitIteration.Returned packet).
Theorem complete worker reader key packet s countersBefore counterValue t0 t1:
 SourceParallelWaitResources.Ready ds hash base gate jobs reader s->
 SourceTypedRefProtocol.cell(SourceParallelInstallBody.waiting s)=Some(S key)->
 SourceTypedRefGetCall.Available nat unit worker(SourceParallelInstallBody.waiting s)->
 SourceCommitSignalMutex.Free worker(SourceParallelInstallBody.mutex s)->
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex s)=None->
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex s)reader=SourceSchedulerMutex.Sleeping->
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler s)->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit reader countersBefore->
 SourceParallelInstallTiming.Clock t1->exists out countersAfter,
 Run worker reader key packet s countersBefore t0 t1 out countersAfter /\
 SourceParallelInstallBody.Resources ds hash base gate jobs reader out /\
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceTypedRefGetCall.Available(list nat)unit reader countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Ready Cell WorkerReady Free Owner Sleeping Packet CounterGood CounterReady Clock.
 destruct(SourceParallelWaitWake.complete ds hash base gate jobs worker reader key s Ready Cell WorkerReady Free Owner Sleeping)
 as(signaled & Signal & SignaledReady & SignaledOwner & Reacquiring & SignaledPromises & SignaledShared & SignaledCell & SignaledWorker & SignaledFree).
 destruct(SourceParallelWaitMutex.resume ds hash base gate jobs reader signaled SignaledReady SignaledOwner Reacquiring)
 as(locked & Acquire & LockedReady & Held & Frame).
 pose proof Frame as Fields;destruct Fields as(LockedPromises & LockedShared & LockedWaiting).
 assert(LockedPacket:SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler locked)).
 { rewrite LockedShared,SignaledShared;exact Packet. }
 destruct(SourceParallelWaitCompleted.complete ds hash base gate jobs reader key packet locked countersBefore counterValue t0 t1 LockedReady Held LockedPacket CounterGood CounterReady Clock)
 as(out & countersAfter & Finished & Resources & OutPacket & Actual & Promises & Cursor & Available & Good).
 exists out,countersAfter;split.
 - exists signaled,locked;split;[exact Signal|split;[exact SignaledPromises|split;[exact SignaledShared|split;[exact Acquire|split;assumption]]]].
 - split;[exact Resources|split;[exact OutPacket|split]].
   + rewrite LockedShared,SignaledShared in Actual;exact Actual.
   + split;[rewrite Promises,LockedPromises;exact SignaledPromises|split;assumption].
Qed.
End Program.
End SourceParallelWaitResume.
Print Assumptions SourceParallelWaitResume.complete.
