(** The actual whole-worker prefix publishes its result, signals the
    commit reader and releases dependents, retaining the optional ready
    head for the commit caller and preserving its source cursor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseSharedPublication SourceDiagnosticInstallPacket
 SourceDiagnosticPromiseView SourcePromiseWorkerExecution SourceSchedulerQueueActorPublish SourceInstallPublicationControl
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorExecution SourceSchedulerQueueActorAmbientRelease
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorState SourceDeferredCallerProgram SourceSchedulerReadyRecords SourceSchedulerRoutedState
 SourceSchedulerQueueActorAmbientCalls SourceCommitWaitSignal SourceCommitSignalMutex SourceTypedRefGetCall
 SourceTypedRefProtocol SourceSchedulerMutex SourceSchedulerMutexFinite.
From ConLeche Require Import SourcePromiseSharedNoMark SourceSchedulerQueueActorRecordRelease SourceSchedulerQueueActorReleaseReturn SourceSchedulerCounterRecordFrames SourceSchedulerGlobalState SourceSchedulerQueueActorReleaseEntry.
From ConLeche Require Import SourcePromiseSharedCursor SourceSchedulerQueueActorCursorEntry.
From ConLeche Require Import SourceSchedulerPublicationRetained.
Unset Implicit Arguments.
Module SourcePromiseSharedRetained.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Theorem complete states s waiting mutex who key next packet cell value:
 SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts states who key next packet->
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready Packet who s->
 SourceSchedulerPublicationReleaseReady.Ready Packet who s->nth_error(SourceSchedulerQueueActorPublish.records Packet s)key=Some cell->
 SourceInstallPublicationControl.ticket Packet cell=SourceInstallPublicationControl.Held who->
 SourceTypedRefProtocol.Good value waiting->SourceTypedRefGetCall.Available nat unit who waiting->
 SourceSchedulerMutex.Valid mutex->SourceSchedulerMutexFinite.Good mutex->SourceCommitSignalMutex.Free who mutex->SourceSchedulerMutex.owner mutex=None->
 exists out waitingOut mutexOut continuation,
 SourcePromiseSharedNoMark.Run mode fuel pins ds hash parts base gate jobs states s waiting mutex who key next out waitingOut mutexOut packet continuation /\
 SourceSchedulerQueueActorAmbientExecution.Runs Packet hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs out /\ SourceSchedulerQueueActorAmbientCalls.Free Packet who out /\
 SourceTypedRefGetCall.Available nat unit who waitingOut /\ (exists last,SourceTypedRefProtocol.Good last waitingOut) /\
 SourceSchedulerMutex.Valid mutexOut /\ SourceSchedulerMutexFinite.Good mutexOut /\ SourceCommitSignalMutex.Free who mutexOut /\ SourceSchedulerMutex.owner mutexOut=None /\ SourceSchedulerQueueActorRecordReady.Ready Packet who out /\ SourceSchedulerPublicationRetained.Ready Packet who continuation out /\ SourceSchedulerQueueActorCursorEntry.cursor Packet out=SourceSchedulerQueueActorCursorEntry.cursor Packet s.
Proof.
 intros Computed Valid RecordReady ReleaseReady At Ticket WaitGood WaitReady MutexValid MutexFinite MutexFree MutexOwner.
 destruct(SourcePromiseSharedCursor.complete mode fuel pins ds hash parts base gate jobs states s who key next packet cell
 Computed Valid RecordReady ReleaseReady At Ticket)
 as(published & deps & Published & PublishedValid & PublishedRecordReady & PublishedReleaseReady & PublishedCursor).
 destruct(SourceCommitWaitSignal.complete who key waiting mutex value WaitGood WaitReady MutexValid MutexFinite MutexFree MutexOwner)
 as(waitingOut & mutexOut & Signal & WaitAfter & WaitLast & MutexAfter & FiniteAfter & FreeAfter & OwnerAfter).
 destruct PublishedReleaseReady as[Counts [answer Actor] Phase Buffer Owner].
 destruct(SourceSchedulerQueueActorRecordRelease.complete Packet hash base gate ds jobs published who key deps answer PublishedValid Counts Actor Phase
 (SourcePromiseSharedPublication.frame mode fuel pins ds hash parts base gate jobs states s who key next published packet deps Published)Buffer Owner)
 as(finished & replies & collected & Released & FinishedValid & FinishedActor & Collect & Receipts & Keys & Collected & Queue & FinishedPhase & Kept & Scheduler & LastReceipts & OwnerDone & CounterDone & Cursor).
 assert(Head:SourceSchedulerRoutedState.buffers Packet(SourceSchedulerQueueActorCounterTicks.routing Packet finished)who=SourceSchedulerQueueActorReleaseReturn.kept(hd_error(SourceSchedulerReadyRecords.ready replies))).
 { rewrite Kept;apply SourceSchedulerQueueActorReleaseReturn.first_kept. }
 exists finished,waitingOut,mutexOut,(hd_error(SourceSchedulerReadyRecords.ready replies));split.
 - eapply SourcePromiseSharedNoMark.body;[exact Published|exact Signal|exact Collect|exact Receipts|exact Keys|exact Collected|exact Queue|exact FinishedActor|reflexivity].
 - split.
   + eapply SourceSchedulerQueueActorAmbientExecution.append;
     [exact(SourcePromiseSharedPublication.executed mode fuel pins ds hash parts base gate jobs states s who key next published packet deps Published)|exact Released].
   + split;[exact FinishedValid|].
     split;[exact FinishedPhase|].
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
End SourcePromiseSharedRetained.
