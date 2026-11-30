(** The complete noMark=true installAndPublish restores the caller's
    release resources for subsequent work. It consumes only the returned
    continuation after literal release; prefix/promise and native marking
    obligations remain explicit. This strengthens the body after a successful
    shared claim: computed promise/packet publication, commitWait get and
    conditional signal, then actual dependent release and queue return.
    Source prefix/promise eligibility and available mutexes are inputs;
    deriving them for the complete worker is a separate invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticSharedPublication SourceDiagnosticInstallPacket
 SourceDiagnosticInstallPublication SourceDiagnosticPromiseView SourceDiagnosticConstructedInstall
 SourceWorkerSlotPrefix SourcePromiseProtocol SourceSchedulerQueueActorPublish SourceInstallPublicationControl
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorExecution SourceSchedulerQueueActorAmbientRelease
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorState SourceDeferredCallerProgram SourceSchedulerReadyRecords SourceSchedulerRoutedState
 SourceSchedulerQueueActorAmbientCalls SourceCommitWaitSignal SourceCommitSignalMutex SourceTypedRefGetCall
 SourceTypedRefProtocol SourceSchedulerMutex SourceSchedulerMutexFinite.
From ConLeche Require Import SourceDiagnosticSharedInstallNoMark SourceSchedulerQueueActorRecordRelease SourceSchedulerQueueActorReleaseReturn SourceSchedulerCounterRecordFrames SourceSchedulerGlobalState SourceSchedulerQueueActorReleaseEntry.
From ConLeche Require Import SourceDiagnosticSharedPublicationCursor SourceSchedulerQueueActorCursorEntry.
Unset Implicit Arguments.
Module SourceDiagnosticSharedInstallCursor.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Theorem complete states s waiting mutex who key cell value:0<parts->key<length ds->
 nth_error states key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready Packet who s->
 SourceSchedulerPublicationReleaseReady.Ready Packet who s->nth_error(SourceSchedulerQueueActorPublish.records Packet s)key=Some cell->
 SourceInstallPublicationControl.ticket Packet cell=SourceInstallPublicationControl.Held who->
 SourceTypedRefProtocol.Good value waiting->SourceTypedRefGetCall.Available nat unit who waiting->
 SourceSchedulerMutex.Valid mutex->SourceSchedulerMutexFinite.Good mutex->SourceCommitSignalMutex.Free who mutex->SourceSchedulerMutex.owner mutex=None->
 exists next out waitingOut mutexOut continuation,
 SourceDiagnosticSharedInstallNoMark.Run mode fuel pins ds hash parts base gate jobs states s waiting mutex who key next out waitingOut mutexOut(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)continuation /\
 SourceSchedulerQueueActorAmbientExecution.Runs Packet hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs out /\ SourceSchedulerQueueActorAmbientCalls.Free Packet who out /\
 SourceWorkerSlotPrefix.EqualBefore(S key)(SourceDiagnosticPromiseView.snapshot next)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts) /\
 SourceTypedRefGetCall.Available nat unit who waitingOut /\ (exists last,SourceTypedRefProtocol.Good last waitingOut) /\
 SourceSchedulerMutex.Valid mutexOut /\ SourceSchedulerMutexFinite.Good mutexOut /\ SourceCommitSignalMutex.Free who mutexOut /\ SourceSchedulerMutex.owner mutexOut=None /\ SourceSchedulerQueueActorRecordReady.Ready Packet who out /\ SourceSchedulerPublicationReleaseReady.Ready Packet who out /\ SourceSchedulerQueueActorCursorEntry.cursor Packet out=SourceSchedulerQueueActorCursorEntry.cursor Packet s.
Proof.
 intros Parts Inside Initial Before Valid RecordReady ReleaseReady At Ticket WaitGood WaitReady MutexValid MutexFinite MutexFree MutexOwner.
 destruct(SourceDiagnosticSharedPublicationCursor.complete mode fuel pins ds hash parts base gate jobs states s who key cell
 Parts Inside Initial Before Valid RecordReady ReleaseReady At Ticket)
 as(next & published & deps & Published & Exact & After & PublishedValid & PublishedRecordReady & PublishedReleaseReady & PublishedCursor).
 destruct(SourceCommitWaitSignal.complete who key waiting mutex value WaitGood WaitReady MutexValid MutexFinite MutexFree MutexOwner)
 as(waitingOut & mutexOut & Signal & WaitAfter & WaitLast & MutexAfter & FiniteAfter & FreeAfter & OwnerAfter).
 destruct PublishedReleaseReady as[Counts [answer Actor] Phase Buffer Owner].
 destruct(SourceSchedulerQueueActorRecordRelease.complete Packet hash base gate ds jobs published who key deps answer PublishedValid Counts Actor Phase
 (SourceDiagnosticSharedPublication.frame mode fuel pins ds hash parts base gate jobs states s who key next published deps Published)Buffer Owner)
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
 exists next,out,waitingOut,mutexOut,(hd_error(SourceSchedulerReadyRecords.ready replies));split.
 - eapply SourceDiagnosticSharedInstallNoMark.body;[exact Published|exact Signal|exact Collect|exact Receipts|exact Keys|exact Collected|exact QueueOut|exact OutActor|symmetry;exact Exact|reflexivity].
 - split.
   + eapply SourceSchedulerQueueActorAmbientExecution.append;
     [exact(SourceDiagnosticSharedPublication.executed mode fuel pins ds hash parts base gate jobs states s who key next published deps Published)|exact ReleaseOut].
   + split;[exact OutValid|].
     split;[exact OutPhase|].
     split;[exact After|].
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
     * split.
       2:{ unfold SourceSchedulerQueueActorCursorEntry.cursor;rewrite SameScheduler.
           destruct Cursor as[SameCursor SameRecords].
           change(SourceSchedulerQueueActorCursorEntry.cursor Packet finished=SourceSchedulerQueueActorCursorEntry.cursor Packet published)in SameCursor.
           change(SourceSchedulerQueueActorCursorEntry.cursor Packet finished=SourceSchedulerQueueActorCursorEntry.cursor Packet s).
           rewrite SameCursor;exact PublishedCursor. }
       constructor.
       -- unfold SourceSchedulerQueueActorReleaseEntry.Ready;rewrite SameScheduler;exact CounterDone.
       -- eexists;exact OutActor.
       -- exact OutPhase.
       -- exact Empty.
       -- exact OwnerDone.
Qed.
End Program.
End SourceDiagnosticSharedInstallCursor.
Print Assumptions SourceDiagnosticSharedInstallCursor.complete.
