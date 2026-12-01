(** The commit caller executes actual tryTake after an empty peek.
    A successful claim executes the whole-worker trace at the unchanged
    promise state, then the literal timed self-install and deferRecord.
    A losing claim reaches the waitDone call site. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerExecution SourcePromiseSelfTimed
 SourceParallelInstallBody SourceParallelInstallClaim SourceParallelInstallTiming
 SourceSchedulerQueueActorTake SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorCursorEntry
 SourceLiveReferenceWrites SourceStats SourceTypedRefProtocol SourceTypedRefGetCall.
Unset Implicit Arguments.
Module SourcePromiseCommitClaim.
Inductive Decision:=SelfInstalled|WaitDone.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call key packet s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter decision:=exists claimed answer,
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs
 (SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler claimed) /\
 SourceSchedulerQueueActorTake.Result SourceParallelInstallBody.Packet(SourcePromiseSelfTimed.caller liveBefore)key
 (SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler claimed)answer /\
 SourceParallelInstallBody.promises claimed=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting claimed=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex claimed=SourceParallelInstallBody.mutex s /\
 match answer with
 |true=>decision=SelfInstalled /\ SourcePromiseSelfTimed.Run mode fuel pins ds hash parts base gate jobs
 key packet claimed liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter
 |false=>decision=WaitDone /\ out=claimed /\ liveAfter=liveBefore /\ selfAfter=selfBefore /\ countersAfter=countersBefore
 end.
Theorem complete key packet checked s liveValues liveBefore selfBefore selfValue countersBefore counterValue t0 ts te t1:
 SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts(SourceParallelInstallBody.promises s)
 (SourcePromiseSelfTimed.caller liveBefore)key checked packet->
 SourceParallelInstallBody.Resources ds hash base gate jobs(SourcePromiseSelfTimed.caller liveBefore)s->
 SourceLiveReferenceWrites.Model liveValues liveBefore->SourceLiveReferenceWrites.Ready(SourcePromiseSelfTimed.caller liveBefore)liveBefore->
 @SourceTypedRefProtocol.Good SourceStats.WStats unit selfValue selfBefore->SourceTypedRefGetCall.Available SourceStats.WStats unit(SourcePromiseSelfTimed.caller liveBefore)selfBefore->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit(SourcePromiseSelfTimed.caller liveBefore)countersBefore->
 SourceParallelInstallTiming.Clock t0->SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->SourceParallelInstallTiming.Clock t1->
 exists out liveAfter selfAfter countersAfter decision,
 Call key packet s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter decision /\
 SourceParallelInstallBody.Resources ds hash base gate jobs(SourcePromiseSelfTimed.caller liveBefore)out /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 (exists values,SourceLiveReferenceWrites.Model values liveAfter) /\ SourceLiveReferenceWrites.Ready(SourcePromiseSelfTimed.caller liveBefore)liveAfter /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit(SourcePromiseSelfTimed.caller liveBefore)selfAfter /\ (exists value,SourceTypedRefProtocol.Good value selfAfter) /\
 SourceTypedRefGetCall.Available(list nat)unit(SourcePromiseSelfTimed.caller liveBefore)countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Computed Resources Model LiveReady SelfGood SelfReady CounterGood CounterReady Clock0 ClockS ClockE Clock1.
 destruct(SourceParallelInstallClaim.complete ds hash base gate jobs(SourcePromiseSelfTimed.caller liveBefore)key s SourceStats.empty None 0 0 Resources)
 as(claimed & answer & Claimed & ClaimResources & Promises & Waiting & Mutex & Result & Successful & ClaimCursor & Advance).
 destruct answer.
 - destruct(Successful eq_refl)as(Inside & cell & At & Ticket).
   assert(ClaimComputed:SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts(SourceParallelInstallBody.promises claimed)
   (SourcePromiseSelfTimed.caller liveBefore)key checked packet)by(rewrite Promises;exact Computed).
   destruct(SourcePromiseSelfTimed.complete mode fuel pins ds hash parts base gate jobs key packet checked claimed cell liveValues liveBefore
   selfBefore selfValue countersBefore counterValue t0 ts te t1 ClaimComputed ClaimResources At Ticket
   Model LiveReady SelfGood SelfReady CounterGood CounterReady Clock0 ClockS ClockE Clock1)
   as(out & liveAfter & selfAfter & countersAfter & Installed & OutResources & PromiseState & Cursor & LiveModel & OutLiveReady & OutSelfReady & OutSelfGood & OutCounterReady & OutCounterGood).
   exists out,liveAfter,selfAfter,countersAfter,SelfInstalled;split.
   + exists claimed,true;split;[exact Claimed|split;[exact Result|split;[exact Promises|split;[exact Waiting|split;[exact Mutex|split;[reflexivity|exact Installed]]]]]].
   + split;[exact OutResources|split;[rewrite Cursor;exact ClaimCursor|split;[exact LiveModel|split;[exact OutLiveReady|split;[exact OutSelfReady|split;[exact OutSelfGood|split;assumption]]]]]].
 - exists claimed,liveBefore,selfBefore,countersBefore,WaitDone;split.
   + exists claimed,false;split;[exact Claimed|split;[exact Result|split;[exact Promises|split;[exact Waiting|split;[exact Mutex|repeat split;reflexivity]]]]].
   + split;[exact ClaimResources|split;[exact ClaimCursor|split;[exists liveValues;exact Model|split;[exact LiveReady|split;[exact SelfReady|split;[exists selfValue;exact SelfGood|split;[exact CounterReady|exists counterValue;exact CounterGood]]]]]]].
Qed.
End Program.
End SourcePromiseCommitClaim.
