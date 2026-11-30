(** The literal successful self-install branch in commitLoop: outer
    clock, selfStats.get, installTimed with a retained release head,
    selfStats.set, optional deferRecord, outer clock and cst.modify.
    Every reference operation is an actual protocol call. Promise
    eligibility, the held claim and external clock replies stay explicit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelInstallRetained
 SourceParallelCommitDefer SourceParallelInstallTiming SourceParallelCommitCounters
 SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefSwapCall SourceTypedRefModifyCall
 SourceLiveReferenceWrites SourceStats SourceSchedulerQueueActorCursorEntry
 SourceDiagnosticInstallPublication SourceDiagnosticConstructedInstall SourceWorkerSlotPrefix SourceDiagnosticPromiseView
 SourcePromiseProtocol SourceSchedulerQueueActorPublish SourceInstallPublicationControl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelCommitSelfTimed.
Definition caller live:=length(SourceLiveReferenceWrites.current live)-1.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Run key s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter:=
 exists timing afterGet getEvents installed continuation setEvents old counterEvents counterValues,
 SourceParallelInstallTiming.Clock t0 /\
 SourceTypedRefGetCall.Call SourceStats.WStats unit (caller liveBefore) selfBefore getEvents afterGet timing /\
 SourceParallelInstallTiming.Runs SourceParallelInstallBody.State SourceParallelInstallBody.Packet
 (SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs)(caller liveBefore) key
 (SourceParallelInstallTiming.mkState SourceParallelInstallBody.State SourceParallelInstallBody.Packet s liveBefore timing(SourceParallelInstallTiming.Start SourceParallelInstallBody.Packet))
 [SourceParallelInstallTiming.ClockRead ts;SourceParallelInstallTiming.LiveBegin;SourceParallelInstallTiming.InstallBody;SourceParallelInstallTiming.ClockRead te;SourceParallelInstallTiming.LiveIdle]
 (SourceParallelInstallTiming.mkState SourceParallelInstallBody.State SourceParallelInstallBody.Packet installed liveAfter(SourceStats.add timing key ts te)
 (SourceParallelInstallTiming.Done SourceParallelInstallBody.Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)continuation)) /\
 SourceTypedRefSwapCall.Call SourceStats.WStats unit (caller liveBefore)(SourceStats.add timing key ts te)afterGet setEvents selfAfter old /\
 SourceParallelCommitDefer.Call ds hash base gate jobs (caller liveBefore) continuation installed out /\
 SourceParallelInstallTiming.Clock t1 /\
 SourceTypedRefModifyCall.Call(list nat)unit (caller liveBefore)(SourceParallelCommitCounters.callback t0 t1)countersBefore counterEvents countersAfter counterValues.
Theorem complete key s cell liveValues liveBefore selfBefore selfValue countersBefore counterValue t0 ts te t1:
 0<parts->key<length ds->
 nth_error(SourceParallelInstallBody.promises s)key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises s))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceParallelInstallBody.Resources ds hash base gate jobs (caller liveBefore) s->
 nth_error(SourceSchedulerQueueActorPublish.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key=Some cell->SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held (caller liveBefore)->
 SourceLiveReferenceWrites.Model liveValues liveBefore->SourceLiveReferenceWrites.Ready (caller liveBefore) liveBefore->
 @SourceTypedRefProtocol.Good SourceStats.WStats unit selfValue selfBefore->SourceTypedRefGetCall.Available SourceStats.WStats unit (caller liveBefore) selfBefore->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit (caller liveBefore) countersBefore->
 SourceParallelInstallTiming.Clock t0->SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->SourceParallelInstallTiming.Clock t1->
 exists out liveAfter selfAfter countersAfter,
 Run key s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter /\
 SourceParallelInstallBody.Resources ds hash base gate jobs (caller liveBefore) out /\
 SourceWorkerSlotPrefix.EqualBefore(S key)(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises out))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts) /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 (exists values,SourceLiveReferenceWrites.Model values liveAfter) /\ SourceLiveReferenceWrites.Ready (caller liveBefore) liveAfter /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit (caller liveBefore) selfAfter /\ (exists value,SourceTypedRefProtocol.Good value selfAfter) /\
 SourceTypedRefGetCall.Available(list nat)unit (caller liveBefore) countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Parts Inside Initial Prefix Resources At Ticket Model LiveReady SelfGood SelfReady CounterGood CounterReady Clock0 ClockS ClockE Clock1.
 destruct(SourceTypedRefGetCall.complete SourceStats.WStats unit (caller liveBefore) selfBefore selfValue SelfGood SelfReady)
 as(getEvents & afterGet & timing & Get & GetBound & GetReady & lastSelf & GetGood).
 destruct(SourceParallelInstallRetained.complete mode fuel pins ds hash parts base gate jobs (caller liveBefore) key s cell Parts Inside Initial Prefix Resources At Ticket)
 as(installed & continuation & Body & Retained & NewPrefix & InstallCursor).
 destruct(SourceParallelInstallTiming.complete SourceParallelInstallBody.State SourceParallelInstallBody.Packet
 (SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs)(caller liveBefore) key s installed _ continuation timing liveValues liveBefore ts te Body Model LiveReady ClockS ClockE)
 as(liveAfter & Timed & LiveModel & LiveAfterReady).
 destruct(SourceTypedRefSwapCall.complete SourceStats.WStats unit (caller liveBefore)(SourceStats.add timing key ts te)afterGet lastSelf GetGood GetReady)
 as(setEvents & selfAfter & old & Stored & SetBound & SelfAfterReady & SelfAfterGood).
 destruct(SourceParallelCommitDefer.complete ds hash base gate jobs (caller liveBefore) continuation installed Retained)
 as(out & Deferred & OutResources & DeferCursor).
 destruct(SourceParallelCommitCounters.complete (caller liveBefore) t0 t1 countersBefore counterValue CounterGood CounterReady)
 as(counterEvents & countersAfter & counterValues & Counters & CountersReady & CountersGood).
 exists out,liveAfter,selfAfter,countersAfter;split.
 - exists timing,afterGet,getEvents,installed,continuation,setEvents,old,counterEvents,counterValues.
   split;[exact Clock0|split;[exact Get|split;[exact Timed|split;[exact Stored|split;[exact Deferred|split;assumption]]]]].
 - split;[exact OutResources|split].
   + destruct Deferred as[Promises _];rewrite Promises;exact NewPrefix.
   + split;[rewrite DeferCursor;exact InstallCursor|split;[eexists;exact LiveModel|split;[exact LiveAfterReady|split;[exact SelfAfterReady|split;[eexists;exact SelfAfterGood|split;[exact CountersReady|eexists;exact CountersGood]]]]]].
Qed.
End Program.
End SourceParallelCommitSelfTimed.
Print Assumptions SourceParallelCommitSelfTimed.complete.
