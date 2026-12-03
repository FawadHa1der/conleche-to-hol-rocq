(** Uncompiled draft. Selected pop commands and queue-reference ticks,
    with all record-array frames derived from the actual operation.
    This is used only under an outer worker PopRunning PC. No arbitrary
    routing, whole-queue history, or output-frame assumption is admitted. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourceDeferredCallerProgram.
From ConLeche Require Import SourceDeferredConcurrentRefs.
From ConLeche Require Import SourceSchedulerQueueActorState.
From ConLeche Require Import SourceSchedulerQueueActorCallEntry.
From ConLeche Require Import SourceSchedulerQueueActorAmbientCalls.
From ConLeche Require Import SourceSchedulerQueueActorCommands.
From ConLeche Require Import SourceSchedulerQueueActorExecution.
From ConLeche Require Import SourceSchedulerQueueActorAmbientExecution.
From ConLeche Require Import SourceSchedulerQueueCommandRecords.
From ConLeche Require Import SourceSchedulerQueueActorPacketOrigin.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourcePromiseCallerAmbient.
From ConLeche Require Import SourcePromiseForeignScheduler.
From ConLeche Require Import SourcePromiseCallerForeign.
From ConLeche Require Import SourcePromiseFineSchedulerExecution.
From ConLeche Require Import SourceParallelInstallBody.
From ConLeche Require Import SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseSelectedQueuePrimitives.
Section Payload.
Context(V:Type).
Section Program.
Variables(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate:nat)(ds:list Declaration)(jobs actor:nat).
Inductive Step:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |command:forall s out,
 SourceSchedulerQueueActorCommands.Step V actor hash base gate ds jobs
  (SourceSchedulerQueueActorState.caller V actor s)out->
 Step s(SourceSchedulerQueueActorState.select V actor s out)
 |count_tick:forall s raw event next,
 SourceTypedRefProtocol.tick actor(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerQueueActorExecution.raw V s))=Some(raw,event)->
 SourceDeferredConcurrentRefs.observe_count(SourceSchedulerQueueActorExecution.raw V s)raw event=Some next->
 Step s(SourceSchedulerQueueActorExecution.refresh V s next)
 |tree_tick:forall s raw event next,
 SourceTypedRefProtocol.tick actor(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerQueueActorExecution.raw V s))=Some(raw,event)->
 SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerQueueActorExecution.raw V s)raw event=Some next->
 Step s(SourceSchedulerQueueActorExecution.refresh V s next).
Theorem actual before after:Step before after->
 SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs before after.
Proof.
 intro Run;apply SourceSchedulerQueueActorAmbientExecution.primitive;destruct Run.
 - apply SourceSchedulerQueueActorExecution.command;exact H.
 - eapply SourceSchedulerQueueActorExecution.count_tick;[exact H|exact H0].
 - eapply SourceSchedulerQueueActorExecution.tree_tick;[exact H|exact H0].
Qed.
Theorem records before after:Step before after->
 SourceSchedulerQueueActorPacketOrigin.records V after=SourceSchedulerQueueActorPacketOrigin.records V before.
Proof.
 intro Run;destruct Run;[eapply SourceSchedulerQueueCommandRecords.selected;exact H|reflexivity|reflexivity].
Qed.
End Program.
End Payload.
Section Caller.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs:nat).
Theorem foreign observer actor common out:
 Step SourceParallelInstallBody.Packet hash base gate ds jobs actor
  (SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared common)))out->
 SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs observer common
  (SourcePromiseCallerAmbient.scheduled common out).
Proof.
 intro Run;apply SourcePromiseCallerForeign.unchanged.
 - apply SourcePromiseForeignScheduler.ambient.
   + eapply actual;exact Run.
   + eapply records;exact Run.
 - eapply records;exact Run.
Qed.
Theorem entry observer actor common previous:
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet
  (SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared common)))actor=
   SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return previous)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet actor
  (SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared common)))->
 SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs observer common
  (SourcePromiseCallerAmbient.scheduled common(SourceSchedulerQueueActorCallEntry.enter SourceParallelInstallBody.Packet
   SourceSchedulerQueueActorCallEntry.Pop actor
   (SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared common))))).
Proof.
 intros At Free;apply SourcePromiseCallerForeign.unchanged.
 - apply SourcePromiseForeignScheduler.ambient;[eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Free]|reflexivity].
 - reflexivity.
Qed.
End Caller.
End SourcePromiseSelectedQueuePrimitives.
