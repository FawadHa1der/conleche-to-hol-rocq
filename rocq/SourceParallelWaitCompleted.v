(** After publication and mutex reacquisition, the actual waitDone
    iteration returns the exact packet and runs unlock/reset/accounting.
    Publication eligibility is derived separately from the actual body. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitIteration SourceParallelWaitResources
 SourceParallelWaitFinish SourceSchedulerDonePackets SourceSchedulerQueueActorDoneRead SourceCommitMutexCalls
 SourceTypedRefProtocol SourceTypedRefGetCall SourceParallelInstallTiming SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorCursorEntry.
Unset Implicit Arguments.
Module SourceParallelWaitCompleted.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key packet s countersBefore counterValue t0 t1:
 SourceParallelWaitResources.Ready ds hash base gate jobs who s->SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex s)->
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler s)->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit who countersBefore->
 SourceParallelInstallTiming.Clock t1->exists out countersAfter,
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s countersBefore t0 t1 out countersAfter(SourceParallelWaitIteration.Returned packet) /\
 SourceParallelInstallBody.Resources ds hash base gate jobs who out /\
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 SourceTypedRefGetCall.Available(list nat)unit who countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Ready Held Packet CounterGood CounterReady Clock.
 destruct(SourceParallelWaitIteration.complete ds hash base gate jobs who key s countersBefore counterValue t0 t1 Ready Held CounterGood CounterReady Clock)
 as(out & countersAfter & result & Run & Endpoint & Actual & Promises & Cursor & Available & Good).
 pose proof Run as Details;destruct Details as(observed & answer & Read & ReadResult & SamePromises & SameWait & SameMutex & Branch).
 destruct(SourceSchedulerQueueActorDoneRead.actual SourceParallelInstallBody.Packet who key packet _ _ answer Packet ReadResult)as[Answer ObservedPacket].
 subst answer;destruct Branch as[Finish Result];subst result.
 exists out,countersAfter;split;[exact Run|split;[exact Endpoint|split]].
 - eapply SourceSchedulerDonePackets.history;[exact Actual|exact(proj1 Ready)|exact Packet].
 - split;[exact Actual|split;[exact Promises|split;[exact Cursor|split;assumption]]].
Qed.
End Program.
End SourceParallelWaitCompleted.
Print Assumptions SourceParallelWaitCompleted.complete.
