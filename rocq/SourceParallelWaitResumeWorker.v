(** The concrete wake/reacquire/completed-read path restores both commit
    and installer resources and retains the active dependency-release
    frames, so the installer can execute its remaining source suffix. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitWake SourceParallelWaitMutex SourceParallelWaitResume
 SourceParallelWaitResources SourceParallelWaitCompletedReleaseFrame SourceParallelWaitWorkerResources SourceParallelInstallTiming
 SourceCommitSignalMutex SourceSchedulerMutex SourceSchedulerMutexCallerFrames SourceSchedulerDonePackets
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorCounterTicks
 SourceTypedRefProtocol SourceTypedRefGetCall.
Unset Implicit Arguments.
Module SourceParallelWaitResumeWorker.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete worker reader key packet s countersBefore counterValue t0 t1:
 SourceParallelWaitResources.Ready ds hash base gate jobs reader s->
 SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet worker(SourceParallelInstallBody.scheduler s)->
 SourceSchedulerPublicationReleaseReady.Ready SourceParallelInstallBody.Packet worker(SourceParallelInstallBody.scheduler s)->
 SourceTypedRefProtocol.cell(SourceParallelInstallBody.waiting s)=Some(S key)->
 SourceTypedRefGetCall.Available nat unit worker(SourceParallelInstallBody.waiting s)->
 SourceCommitSignalMutex.Free worker(SourceParallelInstallBody.mutex s)->
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex s)=None->
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex s)reader=SourceSchedulerMutex.Sleeping->
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler s)->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit reader countersBefore->
 SourceParallelInstallTiming.Clock t1->exists out countersAfter,
 SourceParallelWaitResume.Run ds hash base gate jobs worker reader key packet s countersBefore t0 t1 out countersAfter /\
 SourceParallelInstallBody.Resources ds hash base gate jobs reader out /\ SourceParallelInstallBody.Resources ds hash base gate jobs worker out /\
 SourceSchedulerQueueActorCounterTicks.Frames SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler out) /\
 SourceTypedRefGetCall.Available(list nat)unit reader countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Ready WorkerRecords WorkerRelease Cell WorkerReady Free Owner Sleeping Packet CounterGood CounterReady Clock.
 assert(Different:worker<>reader).
 { intro Equal;subst worker;destruct Free as[Idle|Released];rewrite Sleeping in Idle||rewrite Sleeping in Released;discriminate. }
 destruct(SourceParallelWaitWake.complete ds hash base gate jobs worker reader key s Ready Cell WorkerReady Free Owner Sleeping)
 as(signaled & Signal & SignaledReady & SignaledOwner & Reacquiring & SignaledPromises & SignaledShared & SignaledCell & SignaledWorker & SignaledFree).
 destruct(SourceParallelWaitMutex.resume ds hash base gate jobs reader signaled SignaledReady SignaledOwner Reacquiring)
 as(locked & Acquire & LockedReady & Held & Frame).
 pose proof Frame as Fields;destruct Fields as(LockedPromises & LockedShared & LockedWaiting).
 assert(LockedPacket:SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler locked)).
 { rewrite LockedShared,SignaledShared;exact Packet. }
 destruct(SourceParallelWaitCompletedReleaseFrame.complete ds hash base gate jobs reader key packet locked countersBefore counterValue t0 t1 LockedReady Held LockedPacket CounterGood CounterReady Clock)
 as(out & countersAfter & Finished & Resources & ObserverFrame & ReleaseFrames & OutPacket & Available & Good).
 assert(WorkerResources:SourceParallelInstallBody.Resources ds hash base gate jobs worker out).
 { eapply SourceParallelWaitWorkerResources.restored;[exact Resources|exact ObserverFrame|exact Different| | | |].
   - rewrite LockedShared,SignaledShared;exact WorkerRecords.
   - rewrite LockedShared,SignaledShared;exact WorkerRelease.
   - rewrite LockedWaiting;exact SignaledWorker.
   - unfold SourceCommitSignalMutex.Free;rewrite(SourceSchedulerMutexCallerFrames.acquired _ reader _ Acquire worker Different);exact SignaledFree. }
 exists out,countersAfter;split.
 - exists signaled,locked;split;[exact Signal|split;[exact SignaledPromises|split;[exact SignaledShared|split;[exact Acquire|split;assumption]]]].
 - split;[exact Resources|split;[exact WorkerResources|split]].
   + unfold SourceSchedulerQueueActorCounterTicks.Frames in *;rewrite LockedShared,SignaledShared in ReleaseFrames;exact ReleaseFrames.
   + split;[exact OutPacket|split;assumption].
Qed.
End Program.
End SourceParallelWaitResumeWorker.
Print Assumptions SourceParallelWaitResumeWorker.complete.
