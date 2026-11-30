(** The literal first-read commit dispatch: an actual completed packet
    skips claiming; none runs actual tryTake and either timed self-install
    or reaches waitDone. The unresolved wait call remains explicit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelCommitPeek SourceParallelCommitClaim
 SourceParallelPromiseInvariant SourceParallelCommitSelfTimed SourceParallelInstallTiming
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPeek SourceSchedulerQueueActorCursorEntry
 SourceLiveReferenceWrites SourceStats SourceTypedRefProtocol SourceTypedRefGetCall
 SourceDiagnosticInstallPublication SourceDiagnosticConstructedInstall SourceDiagnosticPromiseView SourceWorkerSlotPrefix.
Unset Implicit Arguments.
Module SourceParallelCommitAcquire.
Inductive Result:=Available(packet:SourceParallelInstallBody.Packet)|Waiting.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call key s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter result:=exists observed answer,
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler observed) /\
 SourceSchedulerQueueActorPeek.Result SourceParallelInstallBody.Packet(SourceParallelCommitSelfTimed.caller liveBefore)key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler observed)answer /\
 SourceParallelInstallBody.promises observed=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting observed=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex observed=SourceParallelInstallBody.mutex s /\
 match answer with
 |Some packet=>result=Available packet /\ out=observed /\ liveAfter=liveBefore /\ selfAfter=selfBefore /\ countersAfter=countersBefore
 |None=>exists decision,
   SourceParallelCommitClaim.Call mode fuel pins ds hash parts base gate jobs key observed liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter decision /\
   result=match decision with SourceParallelCommitClaim.SelfInstalled=>Available(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)|SourceParallelCommitClaim.WaitDone=>Waiting end
 end.
Theorem complete key s liveValues liveBefore selfBefore selfValue countersBefore counterValue t0 ts te t1:
 0<parts->SourceParallelPromiseInvariant.Holds s->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises s))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceParallelInstallBody.Resources ds hash base gate jobs(SourceParallelCommitSelfTimed.caller liveBefore)s->
 SourceLiveReferenceWrites.Model liveValues liveBefore->SourceLiveReferenceWrites.Ready(SourceParallelCommitSelfTimed.caller liveBefore)liveBefore->
 @SourceTypedRefProtocol.Good SourceStats.WStats unit selfValue selfBefore->SourceTypedRefGetCall.Available SourceStats.WStats unit(SourceParallelCommitSelfTimed.caller liveBefore)selfBefore->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit(SourceParallelCommitSelfTimed.caller liveBefore)countersBefore->
 SourceParallelInstallTiming.Clock t0->SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->SourceParallelInstallTiming.Clock t1->
 exists out liveAfter selfAfter countersAfter result,
 Call key s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter result /\
 SourceParallelInstallBody.Resources ds hash base gate jobs(SourceParallelCommitSelfTimed.caller liveBefore)out /\
 SourceParallelPromiseInvariant.Holds out /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 (exists values,SourceLiveReferenceWrites.Model values liveAfter) /\ SourceLiveReferenceWrites.Ready(SourceParallelCommitSelfTimed.caller liveBefore)liveAfter /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit(SourceParallelCommitSelfTimed.caller liveBefore)selfAfter /\ (exists value,SourceTypedRefProtocol.Good value selfAfter) /\
 SourceTypedRefGetCall.Available(list nat)unit(SourceParallelCommitSelfTimed.caller liveBefore)countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Parts Fresh Prefix Resources Model LiveReady SelfGood SelfReady CounterGood CounterReady Clock0 ClockS ClockE Clock1.
 destruct(SourceParallelCommitPeek.complete ds hash base gate jobs(SourceParallelCommitSelfTimed.caller liveBefore)key s Resources)
 as(observed & answer & Peeked & PeekResult & PeekResources & Promises & WaitRef & Mutex & PeekCursor).
 assert(PeekFresh:SourceParallelPromiseInvariant.Holds observed).
 { eapply SourceParallelPromiseInvariant.frame;[exact Peeked|exact(proj1 Resources)|exact Promises|exact Fresh]. }
 destruct answer as[packet|].
 - exists observed,liveBefore,selfBefore,countersBefore,(Available packet);split.
   + exists observed,(Some packet);split;[exact Peeked|split;[exact PeekResult|split;[exact Promises|split;[exact WaitRef|split;[exact Mutex|repeat split;reflexivity]]]]].
   + split;[exact PeekResources|split;[exact PeekFresh|split;[exact PeekCursor|split;[exists liveValues;exact Model|split;[exact LiveReady|split;[exact SelfReady|split;[exists selfValue;exact SelfGood|split;[exact CounterReady|exists counterValue;exact CounterGood]]]]]]]].
 - assert(PeekPrefix:SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises observed))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts))by(rewrite Promises;exact Prefix).
   destruct(SourceParallelCommitClaim.complete mode fuel pins ds hash parts base gate jobs key observed liveValues liveBefore selfBefore selfValue countersBefore counterValue t0 ts te t1 Parts PeekFresh PeekPrefix PeekResources Model LiveReady SelfGood SelfReady CounterGood CounterReady Clock0 ClockS ClockE Clock1)
   as(out & liveAfter & selfAfter & countersAfter & decision & Claimed & OutResources & OutFresh & Cursor & LiveModel & OutLiveReady & OutSelfReady & OutSelfGood & OutCounterReady & OutCounterGood).
   exists out,liveAfter,selfAfter,countersAfter,(match decision with SourceParallelCommitClaim.SelfInstalled=>Available(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)|SourceParallelCommitClaim.WaitDone=>Waiting end);split.
   + exists observed,None;split;[exact Peeked|split;[exact PeekResult|split;[exact Promises|split;[exact WaitRef|split;[exact Mutex|exists decision;split;[exact Claimed|reflexivity]]]]]].
   + split;[exact OutResources|split;[exact OutFresh|split;[rewrite Cursor;exact PeekCursor|split;[exact LiveModel|split;[exact OutLiveReady|split;[exact OutSelfReady|split;[exact OutSelfGood|split;assumption]]]]]]].
Qed.
End Program.
End SourceParallelCommitAcquire.
Print Assumptions SourceParallelCommitAcquire.complete.
