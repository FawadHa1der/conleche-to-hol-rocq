(** The first commitLoop acquisition action is the real shared peekDone.
    It preserves the installer resources and the promise/wait/mutex state;
    a retained none reply is the source guard for the subsequent claim. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceSchedulerQueueActorPeek
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorCursorEntry.
Unset Implicit Arguments.
Module SourceParallelCommitPeek.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key s:SourceParallelInstallBody.Resources ds hash base gate jobs who s->exists out answer,
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorPeek.Result SourceParallelInstallBody.Packet who key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out)answer /\
 SourceParallelInstallBody.Resources ds hash base gate jobs who out /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex out=SourceParallelInstallBody.mutex s /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s).
Proof.
 intros[Valid[Records[Release Rest]]].
 destruct(SourceSchedulerQueueActorPeek.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)who key Valid Records)
 as(shared & answer & Run & After & OutRecords & Cursor & Frame & Result).
 exists(SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)shared(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)),answer.
 split;[exact Run|split;[exact Result|split]].
 - split;[exact After|split;[exact OutRecords|split;[eapply SourceSchedulerPublicationReleaseReady.stable;[exact Frame|exact Release]|exact Rest]]].
 - split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Cursor]]].
Qed.
End Program.
End SourceParallelCommitPeek.
Print Assumptions SourceParallelCommitPeek.complete.
