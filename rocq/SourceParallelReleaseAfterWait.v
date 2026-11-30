(** After the commit reader returns, the installer executes every actual
    dependent decrement, collected queue tail and returned-head transfer.
    Its waiting reference and commit mutex are not modified by this suffix. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceSchedulerQueueActorReleaseResources
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal
 SourceSchedulerQueueActorState SourceDeferredCallerProgram SourceSchedulerReadyRecords SourceSchedulerCounterRecordFrames.
Unset Implicit Arguments.
Module SourceParallelReleaseAfterWait.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Run who(parent:nat)deps s out replies:=
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 map fst replies=deps /\
 SourceSchedulerQueueActorCounterTicks.receipts SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCounterTicks.receipts SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)++replies /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies))) /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex out=SourceParallelInstallBody.mutex s.
Theorem complete who parent deps s:
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->
 nth_error(SourceSchedulerGlobalState.frames SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)))parent=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)->exists out replies,
 Run who parent deps s out replies /\ SourceParallelInstallBody.Resources ds hash base gate jobs who out /\
 SourceSchedulerCounterRecordFrames.Cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out).
Proof.
 intros(Valid & Records & Release & Available & Good & MutexValid & Finite & Free & CommitOwner)Frame.
 destruct Release as[Counts [answer Actor] Phase Buffer Owner].
 destruct(SourceSchedulerQueueActorReleaseResources.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)who parent deps answer Valid Counts Records Actor Phase Frame Buffer Owner)
 as(shared & replies & Actual & After & OutActor & Keys & Receipts & Empty & CounterReady & RecordReady & OutPhase & OutOwner & Cursor).
 exists(SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)shared(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)),replies;split.
 - split;[exact Actual|split;[exact Keys|split;[exact Receipts|split;[exact OutActor|repeat split;reflexivity]]]].
 - split;[|exact Cursor].
   split;[exact After|split;[exact RecordReady|split]].
   + constructor;[exact CounterReady|eexists;exact OutActor|exact OutPhase|exact Empty|exact OutOwner].
   + split;[exact Available|split;[exact Good|split;[exact MutexValid|split;[exact Finite|split;assumption]]]].
Qed.
End Program.
End SourceParallelReleaseAfterWait.
Print Assumptions SourceParallelReleaseAfterWait.complete.
