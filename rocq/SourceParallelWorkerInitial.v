(** Shared worker resources are derived from the actual initialized
    scheduler, empty commit-wait cell and mutex, and unresolved promise
    array. This establishes the base of the repeated worker invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWorkerReady
 SourcePromiseProtocol SourceDiagnosticPromiseView SourceSchedulerQueueActorState SourceDeferredCallerProgram
 SourceTypedRefProtocol SourceSchedulerMutex SourceSchedulerMutexFinite SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorReleaseCollection
 SourceSchedulerStopReference SourceSchedulerLocalCursor SourceSchedulerQueueActorCursorEntry.
Unset Implicit Arguments.
Module SourceParallelWorkerInitial.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition initial:=SourceParallelInstallBody.mkState
 (repeat(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)(length ds))
 (SourceSchedulerQueueActorState.initial SourceParallelInstallBody.Packet hash base gate ds jobs(fun _=>SourceDeferredCallerProgram.Return None))
 (@SourceTypedRefProtocol.initial nat unit 0)SourceSchedulerMutex.initial.
Theorem resources who:SourceParallelInstallBody.Resources ds hash base gate jobs who initial.
Proof.
 split;[apply SourceSchedulerQueueActorAmbientExecution.initialized;intro;constructor|].
 split;[apply SourceSchedulerQueueActorRecordReady.initialized|].
 split.
 - constructor.
   + apply SourceSchedulerQueueActorReleaseCollection.counters_initially_available.
   + exists None;reflexivity.
   + left;reflexivity.
   + reflexivity.
   + reflexivity.
 - split;[left;reflexivity|].
   split;[exists 0;apply SourceTypedRefProtocol.initial_good|].
   split;[apply SourceSchedulerMutex.initialized|].
   split;[apply SourceSchedulerMutexFinite.initialized|].
   split;[left;reflexivity|reflexivity].
Qed.
Theorem initialized who:SourceParallelWorkerReady.Ready ds hash base gate jobs who initial(@SourceTypedRefProtocol.initial bool unit false).
Proof.
 split;[apply resources|].
 split;[left;reflexivity|].
 split;[apply SourceSchedulerStopReference.initial_safe|].
 split;[exists false;apply SourceTypedRefProtocol.initial_good|left;reflexivity].
Qed.
Theorem block who:SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler initial))who=(0,0).
Proof. reflexivity. Qed.
Theorem promise key:key<length ds->nth_error(SourceParallelInstallBody.promises initial)key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot).
Proof. intro Inside;apply nth_error_repeat;exact Inside. Qed.
End Program.
End SourceParallelWorkerInitial.
Print Assumptions SourceParallelWorkerInitial.initialized.
