(** The completed reader's shared frame derives all installer resources
    required for the still-pending dependency release after the handoff. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitCompletedObservers
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady SourceTypedRefGetCall SourceCommitSignalMutex.
Unset Implicit Arguments.
Module SourceParallelWaitWorkerResources.
Theorem restored ds hash base gate jobs reader worker s out:
 SourceParallelInstallBody.Resources ds hash base gate jobs reader out->
 SourceParallelWaitCompletedObservers.Frame reader s out->worker<>reader->
 SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet worker(SourceParallelInstallBody.scheduler s)->
 SourceSchedulerPublicationReleaseReady.Ready SourceParallelInstallBody.Packet worker(SourceParallelInstallBody.scheduler s)->
 SourceTypedRefGetCall.Available nat unit worker(SourceParallelInstallBody.waiting s)->
 SourceCommitSignalMutex.Free worker(SourceParallelInstallBody.mutex s)->
 SourceParallelInstallBody.Resources ds hash base gate jobs worker out.
Proof.
 intros(Valid & ReaderRecords & ReaderRelease & ReaderWait & Good & MutexValid & Finite & ReaderFree & Owner)
 (Stable & Records & Waiting & Mutex)Different WorkerRecords WorkerRelease WorkerWait WorkerFree.
 split;[exact Valid|split;[apply Records;exact WorkerRecords|split;[eapply SourceSchedulerPublicationReleaseReady.stable;[exact Stable|exact WorkerRelease]|split;[apply Waiting;exact WorkerWait|split;[exact Good|split;[exact MutexValid|split;[exact Finite|split;[apply Mutex;assumption|exact Owner]]]]]]]].
Qed.
End SourceParallelWaitWorkerResources.
Print Assumptions SourceParallelWaitWorkerResources.restored.
