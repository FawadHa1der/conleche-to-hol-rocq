(** Uncompiled draft. Concrete cursor calls and counter reply primitives
    selected by the enclosing worker PCs. Each constructor fixes its
    physical/ghost update; the publication-array frame is a conclusion.
    Cursor-block/outer-local alignment and available counter ghost mirrors
    must be derived from initialization before claiming full coverage. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefHistory.
From ConLeche Require Import SourceSchedulerCursorCalls.
From ConLeche Require Import SourceSchedulerLocalCursor.
From ConLeche Require Import SourceSchedulerCursorRecordTicks.
From ConLeche Require Import SourceSchedulerQueueActorCursorEntry.
From ConLeche Require Import SourceSchedulerCounterCells.
From ConLeche Require Import SourceSchedulerGlobalSteps.
From ConLeche Require Import SourceSchedulerGlobalState.
From ConLeche Require Import SourceSchedulerQueueActorCounterTicks.
From ConLeche Require Import SourceSchedulerQueueActorRouting.
From ConLeche Require Import SourceSchedulerQueueActorExecution.
From ConLeche Require Import SourceSchedulerQueueActorAmbientExecution.
From ConLeche Require Import SourceSchedulerQueueActorState.
From ConLeche Require Import SourceSchedulerQueueActorPacketOrigin.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourcePromiseCallerAmbient.
From ConLeche Require Import SourcePromiseCallerForeign.
From ConLeche Require Import SourcePromiseForeignScheduler.
From ConLeche Require Import SourcePromiseFineSchedulerExecution.
From ConLeche Require Import SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseSelectedCursorPrimitives.
Section Payload.
Context(V:Type).
Definition counted s key cell event:=SourceSchedulerQueueActorCounterTicks.advanced V s
 (Some(key,event))None(SourceSchedulerGlobalSteps.replaced V(SourceSchedulerQueueActorCounterTicks.scheduler V s)key cell)None.
Definition taken s local key cell:=SourceSchedulerQueueActorCounterTicks.advanced V s
 (Some(key,SourceTypedRefProtocol.Silent))None
 (SourceSchedulerGlobalSteps.walked V(SourceSchedulerGlobalSteps.replaced V
  (SourceSchedulerQueueActorCounterTicks.scheduler V s)key cell)local)None.
(** Cursor replies are consumed directly by nextReady; destination=None
    records the receipt without enqueueing a release-buffer destination. *)
Definition received s key cell index answer:=SourceSchedulerQueueActorCounterTicks.advanced V s
 None(Some(key,(index,answer)))
 (SourceSchedulerGlobalSteps.replaced V(SourceSchedulerQueueActorCounterTicks.scheduler V s)key cell)None.
Section Program.
Variables(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate:nat)(ds:list Declaration)(jobs actor:nat).
Inductive Step:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |cursor_call:forall s raw,
 SourceTypedRefHistory.invoke nat nat actor(SourceTypedRefHistory.ModifyGet(SourceSchedulerCursorCalls.claim(length ds)))
  (SourceSchedulerCursorRecordTicks.reference V s)=Some raw->
 Step s(SourceSchedulerCursorRecordTicks.move V s
  (SourceSchedulerLocalCursor.invoked(SourceSchedulerQueueActorCursorEntry.cursor V s)raw))
 |cursor_tick:forall s raw event,
 SourceTypedRefProtocol.tick actor(SourceSchedulerCursorRecordTicks.reference V s)=Some(raw,event)->
 Step s(SourceSchedulerCursorRecordTicks.move V s
  (SourceSchedulerLocalCursor.ticked(SourceSchedulerQueueActorCursorEntry.cursor V s)raw event))
 |cursor_take:forall s local key cell after,
 SourceSchedulerLocalCursor.consume actor(SourceSchedulerQueueActorCursorEntry.cursor V s)=Some(local,key)->
 nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->
 SourceSchedulerCounterCells.request actor(Some key)cell=Some after->Step s(taken s local key after)
 |cursor_skip:forall s,
 snd(SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor V s)actor)<=
 fst(SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor V s)actor)->
 Step s(SourceSchedulerCursorRecordTicks.move V s
  (SourceSchedulerLocalCursor.skip actor(SourceSchedulerQueueActorCursorEntry.cursor V s)))
 |count_tick:forall s key cell after event,
 nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->
 SourceSchedulerCounterCells.advance actor cell=Some(after,event)->Step s(counted s key after event)
 |count_reply:forall s key cell after index answer,
 nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->
 SourceSchedulerCounterCells.deliver actor cell=Some(after,(index,answer))->Step s(received s key after index answer).
Theorem actual before after:Step before after->
 SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs before after.
Proof.
 intro Run;apply SourceSchedulerQueueActorAmbientExecution.primitive;
 apply SourceSchedulerQueueActorExecution.routing;destruct Run;
 apply SourceSchedulerQueueActorRouting.scheduler.
 - eapply SourceSchedulerGlobalSteps.cursor_call;exact H.
 - eapply SourceSchedulerGlobalSteps.cursor_tick;exact H.
 - eapply SourceSchedulerGlobalSteps.cursor_take;[exact H|exact H0|exact H1].
 - apply SourceSchedulerGlobalSteps.cursor_skip;exact H.
 - eapply SourceSchedulerGlobalSteps.count_tick;[exact H|exact H0].
 - eapply SourceSchedulerGlobalSteps.count_receive;[exact H|exact H0].
Qed.
Theorem records before after:Step before after->
 SourceSchedulerQueueActorPacketOrigin.records V after=SourceSchedulerQueueActorPacketOrigin.records V before.
Proof. intro Run;destruct Run;reflexivity. Qed.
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
 - apply SourcePromiseForeignScheduler.ambient;[eapply actual;exact Run|eapply records;exact Run].
 - eapply records;exact Run.
Qed.
End Caller.
End SourcePromiseSelectedCursorPrimitives.
