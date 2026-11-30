(** Consume the commit caller's retained continuation by the actual
    deferRecord call, restoring resources for subsequent records while
    preserving promises, commit-wait reference, commit mutex and cursor. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelInstallRetained
 SourceSchedulerQueueActorCommitDefer SourceSchedulerQueueActorCursorEntry.
Unset Implicit Arguments.
Module SourceParallelCommitDefer.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call who answer s out:=
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex out=SourceParallelInstallBody.mutex s /\
 SourceSchedulerQueueActorCommitDefer.Call SourceParallelInstallBody.Packet hash base gate ds jobs who answer(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out).
Theorem complete who answer s:
 SourceParallelInstallRetained.Retained ds hash base gate jobs who answer s->exists out,
 Call who answer s out /\ SourceParallelInstallBody.Resources ds hash base gate jobs who out /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s).
Proof.
 intros[Valid[Records[Retained Rest]]].
 destruct(SourceSchedulerQueueActorCommitDefer.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)who answer Valid Records Retained)
 as(out & Call & Run & After & RecordsAfter & ReleaseAfter & Cursor).
 exists(SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)out(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s));split.
 - split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Call]]].
 - split;[split;[exact After|split;[exact RecordsAfter|split;[exact ReleaseAfter|exact Rest]]]|exact Cursor].
Qed.
End Program.
End SourceParallelCommitDefer.
Print Assumptions SourceParallelCommitDefer.complete.
