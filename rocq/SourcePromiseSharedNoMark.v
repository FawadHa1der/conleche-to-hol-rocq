(** The complete noMark=true body follows the executed whole-worker
    query prefix, actual record publication, commit signal and literal
    dependent release. All reusable caller resources are restored; no
    canonical source-prefix equality is an input. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseSharedPublication SourceDiagnosticInstallPacket
 SourceDiagnosticPromiseView
 SourceSchedulerQueueActorPublish SourceInstallPublicationControl
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorExecution SourceSchedulerQueueActorAmbientRelease
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorState SourceDeferredCallerProgram SourceSchedulerReadyRecords SourceSchedulerRoutedState
 SourceSchedulerQueueActorAmbientCalls SourceCommitWaitSignal SourceCommitSignalMutex SourceTypedRefGetCall
 SourceTypedRefProtocol SourceSchedulerMutex SourceSchedulerMutexFinite.
From ConLeche Require Import SourcePromiseWorkerExecution SourcePromiseArrayHistory SourceDeferredPromiseLookup SourcePredictionLookup SourcePublishedCommit SourceSchedulerQueueActorRecordRelease SourceSchedulerQueueActorReleaseReturn SourceSchedulerCounterRecordFrames SourceSchedulerGlobalState SourceSchedulerQueueActorReleaseEntry.
Unset Implicit Arguments.
Module SourcePromiseSharedNoMark.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Inductive Run states s waiting mutex who key next out waitingOut mutexOut packet continuation:Prop:=
 |body:forall published deps replies collected,
   SourcePromiseSharedPublication.Run mode fuel pins ds hash parts base gate jobs states s who key next published packet deps->
   SourceCommitWaitSignal.Run who key waiting mutex waitingOut mutexOut->
   SourceSchedulerQueueActorExecution.Runs Packet hash base gate ds jobs published collected->
   SourceSchedulerQueueActorCounterTicks.receipts Packet collected=SourceSchedulerQueueActorCounterTicks.receipts Packet published++replies->
   map fst replies=deps->
   SourceSchedulerRoutedState.buffers Packet(SourceSchedulerQueueActorCounterTicks.routing Packet collected)who=SourceSchedulerReadyRecords.ready replies->
   SourceSchedulerQueueActorAmbientExecution.Runs Packet hash base gate ds jobs collected out->
   SourceSchedulerQueueActorState.actors Packet out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies)))->
   continuation=hd_error(SourceSchedulerReadyRecords.ready replies)->
   Run states s waiting mutex who key next out waitingOut mutexOut packet continuation.
Theorem complete states s waiting mutex who key next packet cell value:
 SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts states who key next packet->
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready Packet who s->
 SourceSchedulerPublicationReleaseReady.Ready Packet who s->nth_error(SourceSchedulerQueueActorPublish.records Packet s)key=Some cell->
 SourceInstallPublicationControl.ticket Packet cell=SourceInstallPublicationControl.Held who->
 SourceTypedRefProtocol.Good value waiting->SourceTypedRefGetCall.Available nat unit who waiting->
 SourceSchedulerMutex.Valid mutex->SourceSchedulerMutexFinite.Good mutex->SourceCommitSignalMutex.Free who mutex->SourceSchedulerMutex.owner mutex=None->
 exists out waitingOut mutexOut continuation,
 Run states s waiting mutex who key next out waitingOut mutexOut packet continuation /\
 SourceSchedulerQueueActorAmbientExecution.Runs Packet hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs out /\ SourceSchedulerQueueActorAmbientCalls.Free Packet who out /\
 SourceTypedRefGetCall.Available nat unit who waitingOut /\ (exists last,SourceTypedRefProtocol.Good last waitingOut) /\
 SourceSchedulerMutex.Valid mutexOut /\ SourceSchedulerMutexFinite.Good mutexOut /\ SourceCommitSignalMutex.Free who mutexOut /\ SourceSchedulerMutex.owner mutexOut=None /\ SourceSchedulerQueueActorRecordReady.Ready Packet who out /\ SourceSchedulerPublicationReleaseReady.Ready Packet who out.
Proof.
 intros Computation Valid RecordReady ReleaseReady At Ticket WaitGood WaitReady MutexValid MutexFinite MutexFree MutexOwner.
 destruct(SourcePromiseSharedPublication.complete mode fuel pins ds hash parts base gate jobs states s who key next packet cell
 Computation Valid RecordReady ReleaseReady At Ticket)
 as(published & deps & Published & PublishedValid & PublishedRecordReady & PublishedReleaseReady).
 destruct(SourceCommitWaitSignal.complete who key waiting mutex value WaitGood WaitReady MutexValid MutexFinite MutexFree MutexOwner)
 as(waitingOut & mutexOut & Signal & WaitAfter & WaitLast & MutexAfter & FiniteAfter & FreeAfter & OwnerAfter).
 destruct PublishedReleaseReady as[Counts [answer Actor] Phase Buffer Owner].
 destruct(SourceSchedulerQueueActorRecordRelease.complete Packet hash base gate ds jobs published who key deps answer PublishedValid Counts Actor Phase
 (SourcePromiseSharedPublication.frame mode fuel pins ds hash parts base gate jobs states s who key next published packet deps Published)Buffer Owner)
 as(finished & replies & collected & Released & FinishedValid & FinishedActor & Collect & Receipts & Keys & Collected & Queue & FinishedPhase & Kept & Scheduler & LastReceipts & OwnerDone & CounterDone & Cursor).
 assert(Head:SourceSchedulerRoutedState.buffers Packet(SourceSchedulerQueueActorCounterTicks.routing Packet finished)who=SourceSchedulerQueueActorReleaseReturn.kept(hd_error(SourceSchedulerReadyRecords.ready replies))).
 { rewrite Kept;apply SourceSchedulerQueueActorReleaseReturn.first_kept. }
 destruct(SourceSchedulerQueueActorReleaseReturn.complete Packet hash base gate ds jobs finished who _ FinishedValid FinishedActor Head)as[Return[Returned OutValid]].
 set(out:=SourceSchedulerQueueActorReleaseReturn.consume Packet who finished).
 pose proof(SourceSchedulerQueueActorReleaseReturn.frame Packet who finished)as[Empty[SameScheduler[SameReceipts[SameActors Physical]]]].
 change(SourceSchedulerQueueActorState.actors Packet out=SourceSchedulerQueueActorState.actors Packet finished)in SameActors.
 change(SourceSchedulerQueueActorCounterTicks.scheduler Packet out=SourceSchedulerQueueActorCounterTicks.scheduler Packet finished)in SameScheduler.
 assert(OutActor:SourceSchedulerQueueActorState.actors Packet out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies))))by(rewrite SameActors;exact FinishedActor).
 assert(OutPhase:SourceSchedulerQueueActorAmbientCalls.Free Packet who out)by(apply SourceSchedulerQueueActorReleaseReturn.free;exact FinishedPhase).
 assert(QueueOut:SourceSchedulerQueueActorAmbientExecution.Runs Packet hash base gate ds jobs collected out).
 { eapply SourceSchedulerQueueActorAmbientExecution.append;[exact Queue|eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Returned|constructor]]. }
 assert(ReleaseOut:SourceSchedulerQueueActorAmbientExecution.Runs Packet hash base gate ds jobs published out).
 { eapply SourceSchedulerQueueActorAmbientExecution.append;[exact Released|eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Returned|constructor]]. }
 exists out,waitingOut,mutexOut,(hd_error(SourceSchedulerReadyRecords.ready replies));split.
 - eapply body;[exact Published|exact Signal|exact Collect|exact Receipts|exact Keys|exact Collected|exact QueueOut|exact OutActor|reflexivity].
 - split.
   + eapply SourceSchedulerQueueActorAmbientExecution.append;
     [exact(SourcePromiseSharedPublication.executed mode fuel pins ds hash parts base gate jobs states s who key next published packet deps Published)|exact ReleaseOut].
   + split;[exact OutValid|].
     split;[exact OutPhase|].
     split;[exact WaitAfter|].
     split;[exact WaitLast|].
     split;[exact MutexAfter|].
     split;[exact FiniteAfter|].
     split;[exact FreeAfter|].
     split;[exact OwnerAfter|].
     split.
     * unfold SourceSchedulerQueueActorRecordReady.Ready;rewrite SameScheduler.
       destruct Cursor as[Cursor Records].
       change(SourceSchedulerGlobalState.records Packet(SourceSchedulerQueueActorCounterTicks.scheduler Packet finished)=SourceSchedulerGlobalState.records Packet(SourceSchedulerQueueActorCounterTicks.scheduler Packet published))in Records.
       rewrite Records;exact PublishedRecordReady.
     * constructor.
       -- unfold SourceSchedulerQueueActorReleaseEntry.Ready;rewrite SameScheduler;exact CounterDone.
       -- eexists;exact OutActor.
       -- exact OutPhase.
       -- exact Empty.
       -- exact OwnerDone.
Qed.
Theorem exact states s waiting mutex who key next out waitingOut mutexOut packet continuation final:
 0<parts->Run states s waiting mutex who key next out waitingOut mutexOut packet continuation->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot next final->
 packet=SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key.
Proof.
 intros Parts Executed Later;destruct Executed.
 eapply SourcePromiseSharedPublication.exact;[exact Parts|exact H|exact Later].
Qed.
End Program.
End SourcePromiseSharedNoMark.

