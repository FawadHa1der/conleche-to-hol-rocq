(** Control of release on an initialized published dependency row.  The
    loop issues one real decrement, waits for its actual reply, and only
    then advances to the next dependency.  The collected tail uses the
    literal queue program, through selected commands and physical ticks.
    There is no generic ambient-execution or packet-receipt premise.
    Other task instructions must be composed by the enclosing task model;
    this module does not assume their progress or eventual termination. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorCommands SourceSchedulerQueueActorRouting
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorCallEntry SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerCounterCells SourceSchedulerRoutedState
 SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerQueueActorPacketOrigin SourceSchedulerQueueCommandRecords SourceSchedulerRecordTrace
 SourceDeferredCallerProgram SourceDeferredConcurrentRefs SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseControl.
Inductive Phase:=Begin|Collect|Waiting(key:nat)|QueueEntry|Queuing|Done(answer:option nat).
Section Payload.
Context(V:Type).
Record State:=state{physical:SourceSchedulerQueueActorState.State V;phase:Phase}.
Local Notation scheduler := (SourceSchedulerQueueActorCounterTicks.scheduler V).
Local Notation advanced := (SourceSchedulerQueueActorCounterTicks.advanced V).
Local Notation records := (SourceSchedulerQueueActorPacketOrigin.records V).
Variables(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate:nat)(ds:list Declaration)(jobs owner parent:nat).
Inductive Step:State->State->Prop:=
 |missing:forall s,nth_error(SourceSchedulerGlobalState.frames V(scheduler s))parent=None->
   Step(state s Begin)(state s(Done None))
 |begin:forall s deps,
   nth_error(SourceSchedulerGlobalState.frames V(scheduler s))parent=
    Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)->
   SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)owner=[]->
   Step(state s Begin)(state s Collect)
 |invoke:forall s key frames cell next,
   SourceReleaseFrameLifecycle.issue parent(SourceSchedulerGlobalState.frames V(scheduler s))=Some(frames,key)->
   nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->
   SourceSchedulerCounterCells.request owner(Some parent)cell=Some next->
   Step(state s Collect)(state(advanced s(Some(key,SourceTypedRefProtocol.Silent))None
    (SourceSchedulerGlobalSteps.released V(scheduler s)parent key frames next)None)(Waiting key))
 |tick:forall s key cell caller next event,
   nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->
   SourceSchedulerCounterCells.advance caller cell=Some(next,event)->
   Step(state s(Waiting key))(state(advanced s(Some(key,event))None
    (SourceSchedulerGlobalSteps.replaced V(scheduler s)key next)None)(Waiting key))
 |receive:forall s key cell next index ready,
   nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->
   SourceSchedulerCounterCells.deliver owner cell=Some(next,(index,ready))->
   Step(state s(Waiting key))(state(advanced s None(Some(key,(index,ready)))
    (SourceSchedulerGlobalSteps.replaced V(scheduler s)key next)(Some owner))Collect)
 |collected:forall s slot,
   nth_error(SourceSchedulerGlobalState.frames V(scheduler s))parent=Some slot->
   SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)=
    length(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))->
   Step(state s Collect)(state s QueueEntry)
 |enter:forall s answer,
   SourceSchedulerQueueActorState.actors V s owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
   SourceSchedulerQueueActorAmbientCalls.Free V owner s->
   Step(state s QueueEntry)(state(SourceSchedulerQueueActorCallEntry.enter V SourceSchedulerQueueActorCallEntry.CollectedRelease owner s)Queuing)
 |command:forall s out,
   SourceSchedulerQueueActorCommands.Step V owner hash base gate ds jobs(SourceSchedulerQueueActorState.caller V owner s)out->
   Step(state s Queuing)(state(SourceSchedulerQueueActorState.select V owner s out)Queuing)
 |queue_count_tick:forall s caller ref event next,
   SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerQueueActorExecution.raw V s))=Some(ref,event)->
   SourceDeferredConcurrentRefs.observe_count(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->
   Step(state s Queuing)(state(SourceSchedulerQueueActorExecution.refresh V s next)Queuing)
 |queue_tree_tick:forall s caller ref event next,
   SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerQueueActorExecution.raw V s))=Some(ref,event)->
   SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->
   Step(state s Queuing)(state(SourceSchedulerQueueActorExecution.refresh V s next)Queuing)
 |finish:forall s answer,
   SourceSchedulerQueueActorState.actors V s owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
   Step(state s Queuing)(state s(Done answer)).
Theorem actual_one before after:Step before after->physical after=physical before\/
 SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs(physical before)(physical after).
Proof.
 intro Run;destruct Run;cbn[physical];try(left;reflexivity);right.
 - apply SourceSchedulerQueueActorAmbientExecution.primitive;apply SourceSchedulerQueueActorExecution.routing;
   apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.release_call;eassumption.
 - apply SourceSchedulerQueueActorAmbientExecution.primitive;apply SourceSchedulerQueueActorExecution.routing;
   apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.count_tick;eassumption.
 - apply SourceSchedulerQueueActorAmbientExecution.primitive;apply SourceSchedulerQueueActorExecution.routing;
   apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.count_receive;eassumption.
 - eapply SourceSchedulerQueueActorAmbientExecution.entry;eassumption.
 - apply SourceSchedulerQueueActorAmbientExecution.primitive;apply SourceSchedulerQueueActorExecution.command;exact H.
 - apply SourceSchedulerQueueActorAmbientExecution.primitive;eapply SourceSchedulerQueueActorExecution.count_tick;eassumption.
 - apply SourceSchedulerQueueActorAmbientExecution.primitive;eapply SourceSchedulerQueueActorExecution.tree_tick;eassumption.
Qed.
Theorem record_frame before after:Step before after->records(physical after)=records(physical before).
Proof.
 intro Run;destruct Run;try reflexivity.
 eapply SourceSchedulerQueueCommandRecords.selected;exact H.
Qed.
Inductive Runs:State->State->Prop:=
 |done:forall s,Runs s s
 |more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem actual before after:Runs before after->
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs(physical before)(physical after).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];[constructor|].
 destruct(actual_one s mid First)as[Same|Actual].
 - rewrite<-Same;exact IH.
 - eapply SourceSchedulerRecordTrace.ambient_more;[exact Actual|exact(record_frame s mid First)|exact IH].
Qed.
(** The source's absent dependency-counter branch is unreachable on a
    valid initialized row; this is derived, not a guard on a reply value. *)
Theorem count_present s slot key:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 nth_error(SourceSchedulerGlobalState.frames V(scheduler s))parent=Some slot->
 nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))
  (SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot))=Some key->
 exists cell,nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell.
Proof.
 intros Valid Frame At;destruct(SourceSchedulerQueueActorReleaseEntry.cell V hash base gate ds jobs s parent slot key Valid Frame At)as[cell[Read Good]];
 exists cell;exact Read.
Qed.
End Payload.
End SourceSchedulerReleaseControl.
Print Assumptions SourceSchedulerReleaseControl.actual.
Print Assumptions SourceSchedulerReleaseControl.count_present.
