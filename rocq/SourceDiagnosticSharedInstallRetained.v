(** The literal installAndPublish return keeps exactly its optional
    ready head for the commit caller. No worker-return consume occurs;
    the caller must execute deferRecord on the retained singleton.
    Actual publication, signaling, release and cursor frames are derived. *)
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
From ConLeche Require Import SourceSchedulerPublicationRetained.
Unset Implicit Arguments.
Module SourceDiagnosticSharedInstallRetained.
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
 SourceSchedulerMutex.Valid mutexOut /\ SourceSchedulerMutexFinite.Good mutexOut /\ SourceCommitSignalMutex.Free who mutexOut /\ SourceSchedulerMutex.owner mutexOut=None /\ SourceSchedulerQueueActorRecordReady.Ready Packet who out /\ SourceSchedulerPublicationRetained.Ready Packet who continuation out /\ SourceSchedulerQueueActorCursorEntry.cursor Packet out=SourceSchedulerQueueActorCursorEntry.cursor Packet s.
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
 exists next,finished,waitingOut,mutexOut,(hd_error(SourceSchedulerReadyRecords.ready replies));split.
 - eapply SourceDiagnosticSharedInstallNoMark.body;[exact Published|exact Signal|exact Collect|exact Receipts|exact Keys|exact Collected|exact Queue|exact FinishedActor|symmetry;exact Exact|reflexivity].
 - split.
   + eapply SourceSchedulerQueueActorAmbientExecution.append;
     [exact(SourceDiagnosticSharedPublication.executed mode fuel pins ds hash parts base gate jobs states s who key next published deps Published)|exact Released].
   + split;[exact FinishedValid|].
     split;[exact FinishedPhase|].
     split;[exact After|].
     split;[exact WaitAfter|].
     split;[exact WaitLast|].
     split;[exact MutexAfter|].
     split;[exact FiniteAfter|].
     split;[exact FreeAfter|].
     split;[exact OwnerAfter|].
     split.
     * unfold SourceSchedulerQueueActorRecordReady.Ready.
       destruct Cursor as[SameCursor Records].
       change(SourceSchedulerGlobalState.records Packet(SourceSchedulerQueueActorCounterTicks.scheduler Packet finished)=SourceSchedulerGlobalState.records Packet(SourceSchedulerQueueActorCounterTicks.scheduler Packet published))in Records.
       rewrite Records;exact PublishedRecordReady.
     * split.
       -- constructor;[exact CounterDone|exact FinishedActor|exact FinishedPhase|exact Head|exact OwnerDone].
       -- destruct Cursor as[SameCursor SameRecords].
          change(SourceSchedulerQueueActorCursorEntry.cursor Packet finished=SourceSchedulerQueueActorCursorEntry.cursor Packet published)in SameCursor.
          rewrite SameCursor;exact PublishedCursor.

Qed.
End Program.
End SourceDiagnosticSharedInstallRetained.
Print Assumptions SourceDiagnosticSharedInstallRetained.complete.
