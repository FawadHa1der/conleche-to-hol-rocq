(** After a none peekDone reply, the commit caller performs actual
    tryTake. True derives the ticket, bound and fresh promise, then runs
    the complete timed self-install. False reaches the waitDone call
    site, with unchanged statistics/live references. Waiting itself is
    the next source call, not an assumed successful result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelInstallClaim
 SourceParallelPromiseInvariant SourceParallelCommitSelfTimed SourceParallelCommitSelfFresh
 SourceSchedulerQueueActorTake SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorCursorEntry
 SourceLiveReferenceWrites SourceStats SourceTypedRefProtocol SourceTypedRefGetCall SourceParallelInstallTiming
 SourceDiagnosticInstallPublication SourceDiagnosticConstructedInstall SourceDiagnosticPromiseView SourceWorkerSlotPrefix.
Unset Implicit Arguments.
Module SourceParallelCommitClaim.
Inductive Decision:=SelfInstalled|WaitDone.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call key s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter decision:=exists claimed answer,
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler claimed) /\
 SourceSchedulerQueueActorTake.Result SourceParallelInstallBody.Packet(SourceParallelCommitSelfTimed.caller liveBefore)key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler claimed)answer /\
 SourceParallelInstallBody.promises claimed=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting claimed=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex claimed=SourceParallelInstallBody.mutex s /\
 match answer with
 |true=>decision=SelfInstalled /\ SourceParallelCommitSelfTimed.Run mode fuel pins ds hash parts base gate jobs key claimed liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter
 |false=>decision=WaitDone /\ out=claimed /\ liveAfter=liveBefore /\ selfAfter=selfBefore /\ countersAfter=countersBefore
 end.
Theorem complete key s liveValues liveBefore selfBefore selfValue countersBefore counterValue t0 ts te t1:
 0<parts->SourceParallelPromiseInvariant.Holds s->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises s))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceParallelInstallBody.Resources ds hash base gate jobs(SourceParallelCommitSelfTimed.caller liveBefore)s->
 SourceLiveReferenceWrites.Model liveValues liveBefore->SourceLiveReferenceWrites.Ready(SourceParallelCommitSelfTimed.caller liveBefore)liveBefore->
 @SourceTypedRefProtocol.Good SourceStats.WStats unit selfValue selfBefore->SourceTypedRefGetCall.Available SourceStats.WStats unit(SourceParallelCommitSelfTimed.caller liveBefore)selfBefore->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit(SourceParallelCommitSelfTimed.caller liveBefore)countersBefore->
 SourceParallelInstallTiming.Clock t0->SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->SourceParallelInstallTiming.Clock t1->
 exists out liveAfter selfAfter countersAfter decision,
 Call key s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter decision /\
 SourceParallelInstallBody.Resources ds hash base gate jobs(SourceParallelCommitSelfTimed.caller liveBefore)out /\
 SourceParallelPromiseInvariant.Holds out /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 (exists values,SourceLiveReferenceWrites.Model values liveAfter) /\ SourceLiveReferenceWrites.Ready(SourceParallelCommitSelfTimed.caller liveBefore)liveAfter /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit(SourceParallelCommitSelfTimed.caller liveBefore)selfAfter /\ (exists value,SourceTypedRefProtocol.Good value selfAfter) /\
 SourceTypedRefGetCall.Available(list nat)unit(SourceParallelCommitSelfTimed.caller liveBefore)countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Parts Fresh Prefix Resources Model LiveReady SelfGood SelfReady CounterGood CounterReady Clock0 ClockS ClockE Clock1.
 destruct(SourceParallelInstallClaim.complete ds hash base gate jobs(SourceParallelCommitSelfTimed.caller liveBefore)key s SourceStats.empty None 0 0 Resources)
 as(claimed & answer & Claimed & ClaimResources & Promises & Waiting & Mutex & Result & Successful & ClaimCursor & Advance).
 assert(ClaimFresh:SourceParallelPromiseInvariant.Holds claimed).
 { eapply SourceParallelPromiseInvariant.frame;[exact Claimed|exact(proj1 Resources)|exact Promises|exact Fresh]. }
 destruct answer.
 - destruct(Successful eq_refl)as(Inside & cell & At & Ticket).
   assert(ClaimInitial:nth_error(SourceParallelInstallBody.promises claimed)key=Some(SourcePromiseProtocol.SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)).
   { eapply SourceParallelPromiseInvariant.claimed;[exact Resources|exact Fresh|exact Result|exact Promises]. }
   assert(ClaimPrefix:SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises claimed))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts))by(rewrite Promises;exact Prefix).
   destruct(SourceParallelCommitSelfTimed.complete mode fuel pins ds hash parts base gate jobs key claimed cell liveValues liveBefore selfBefore selfValue countersBefore counterValue t0 ts te t1
    Parts Inside ClaimInitial ClaimPrefix ClaimResources At Ticket Model LiveReady SelfGood SelfReady CounterGood CounterReady Clock0 ClockS ClockE Clock1)
   as(out & liveAfter & selfAfter & countersAfter & Installed & OutResources & OutPrefix & Cursor & LiveModel & OutLiveReady & OutSelfReady & OutSelfGood & OutCounterReady & OutCounterGood).
   exists out,liveAfter,selfAfter,countersAfter,SelfInstalled;split.
   + exists claimed,true;split;[exact Claimed|split;[exact Result|split;[exact Promises|split;[exact Waiting|split;[exact Mutex|split;[reflexivity|exact Installed]]]]]].
   + split;[exact OutResources|split].
     * eapply SourceParallelCommitSelfFresh.preserved;[exact Installed|exact ClaimResources|exact ClaimFresh].
     * split;[rewrite Cursor;exact ClaimCursor|split;[exact LiveModel|split;[exact OutLiveReady|split;[exact OutSelfReady|split;[exact OutSelfGood|split;assumption]]]]].
 - exists claimed,liveBefore,selfBefore,countersBefore,WaitDone;split.
   + exists claimed,false;split;[exact Claimed|split;[exact Result|split;[exact Promises|split;[exact Waiting|split;[exact Mutex|repeat split;reflexivity]]]]].
   + split;[exact ClaimResources|split;[exact ClaimFresh|split;[exact ClaimCursor|split;[exists liveValues;exact Model|split;[exact LiveReady|split;[exact SelfReady|split;[exists selfValue;exact SelfGood|split;[exact CounterReady|exists counterValue;exact CounterGood]]]]]]]].
Qed.
End Program.
End SourceParallelCommitClaim.
Print Assumptions SourceParallelCommitClaim.complete.
