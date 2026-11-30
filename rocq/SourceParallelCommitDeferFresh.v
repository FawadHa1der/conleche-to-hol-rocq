(** A literal commit deferRecord preserves the fresh-promise invariant.
    The selected queue call is projected from its actual entry and steps;
    no record-frame premise is supplied by the caller. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelCommitDefer SourceParallelPromiseInvariant
 SourceSchedulerClaimPromises SourceSchedulerQueueActorExecution SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorCallEntry SourceSchedulerQueueActorState SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceParallelCommitDeferFresh.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem preserved who answer s out:
 SourceParallelCommitDefer.Call ds hash base gate jobs who answer s out->
 SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceParallelPromiseInvariant.Holds s->SourceParallelPromiseInvariant.Holds out.
Proof.
 intros[Promises[Waiting[Mutex Called]]]Valid Actor Before.
 unfold SourceParallelPromiseInvariant.Holds;rewrite Promises.
 destruct answer as[key|].
 - assert(EntryValid:SourceSchedulerQueueActorState.Valid SourceParallelInstallBody.Packet hash base gate ds jobs(SourceSchedulerQueueActorCallEntry.enter SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCallEntry.Defer key)who(SourceParallelInstallBody.scheduler s))).
   { apply SourceSchedulerQueueActorCallEntry.valid;exact(proj1 Valid). }
   assert(EntryQuiet:SourceSchedulerQueueActorState.Quiet SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCallEntry.enter SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCallEntry.Defer key)who(SourceParallelInstallBody.scheduler s))).
   { eapply SourceSchedulerQueueActorCallEntry.quiet;[exact Actor|exact(proj1(proj2 Valid))]. }
   destruct(SourceSchedulerQueueActorExecution.history SourceParallelInstallBody.Packet hash base gate ds jobs _ _ Called EntryValid EntryQuiet)as(After & Quiet & Actual).
   eapply SourceSchedulerClaimPromises.raw_history;[exact Actual|exact Before].
 - unfold SourceSchedulerQueueActorCommitDefer.SourceSchedulerQueueActorCommitDefer.Call in Called;rewrite Called;exact Before.
Qed.
End Program.
End SourceParallelCommitDeferFresh.
Print Assumptions SourceParallelCommitDeferFresh.preserved.
