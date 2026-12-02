(** Completed literal workerLoop executions. The constructors follow the
    source selection, actual tryTake boolean, timed install and recursive
    call. They require neither expected results nor generic runtime traces.
    This operational relation models the marking-free installer path. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMixedLive
 SourceParallelRuntimeControlledTiming SourceParallelReadWorkerSelection SourcePromiseRecordCall
 SourceSchedulerNextReadyControl SourceSchedulerWorkerControl SourceStats SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadWorkerProgram.
Definition Value:=SourceParallelRuntimeMixedLive.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner lane:nat).
Definition Claim(key:nat)(before after:SourceParallelCallerMachine.State Value)(answer:bool):=
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value before)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value after)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken answer))) /\
 after=SourceParallelCallerMachine.scheduled Value before(SourceParallelCallerMachine.caller Value after).
Inductive Run:SourceStats.WStats->option nat->nat->nat->SourceParallelCallerMachine.State Value->
 list(SourceSchedulerWorkerControl.Event SourceStats.WStats)->SourceParallelCallerMachine.State Value->SourceStats.WStats->nat->nat->Prop:=
 |stopped:forall timing cont low high before outLow outHigh after search,
 SourceParallelReadWorkerSelection.Call Value ds hash base gate jobs owner cont low high before None outLow outHigh after search->
 Run timing cont low high before(SourceParallelReadWorkerSelection.events cont search)after timing outLow outHigh
 |lost:forall timing cont low high before key outLow outHigh selected search claimed events after final finalLow finalHigh,
 SourceParallelReadWorkerSelection.Call Value ds hash base gate jobs owner cont low high before(Some key)outLow outHigh selected search->
 Claim key selected claimed false->
 Run timing None outLow outHigh claimed events after final finalLow finalHigh->
 Run timing cont low high before
 (SourceParallelReadWorkerSelection.events cont search++SourceSchedulerWorkerControl.Taken SourceStats.WStats false::events)after final finalLow finalHigh
 |installed:forall timing cont low high before key outLow outHigh selected search claimed completed nextTiming packet next events after final finalLow finalHigh,
 SourceParallelReadWorkerSelection.Call Value ds hash base gate jobs owner cont low high before(Some key)outLow outHigh selected search->
 Claim key selected claimed true->
 SourceParallelRuntimeControlledTiming.Executed mode fuel pins ds hash parts base gate jobs owner lane key claimed timing completed nextTiming packet next->
 Run nextTiming next outLow outHigh completed events after final finalLow finalHigh->
 Run timing cont low high before
 (SourceParallelReadWorkerSelection.events cont search++SourceSchedulerWorkerControl.Taken SourceStats.WStats true::SourceSchedulerWorkerControl.Installed SourceStats.WStats next nextTiming::events)
 after final finalLow finalHigh.
End Program.
End SourceParallelReadWorkerProgram.
