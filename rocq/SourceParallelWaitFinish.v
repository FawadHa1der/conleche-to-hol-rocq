(** After the wait loop reads a completed record, waitDone unlocks,
    resets commitWait to zero, reads its second clock and updates the
    source sleep counters through an actual modifyGet call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources SourceParallelWaitCounters
 SourceParallelInstallTiming SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefSwapCall SourceTypedRefModifyCall
 SourceCommitMutexCalls SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceParallelWaitFinish.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Run who s countersBefore t0 t1 out countersAfter:=exists resetEvents old counterEvents actual,
 SourceSchedulerMutex.unlock who(SourceParallelInstallBody.mutex s)=Some(SourceParallelInstallBody.mutex out) /\
 SourceTypedRefSwapCall.Call nat unit who 0(SourceParallelInstallBody.waiting s)resetEvents(SourceParallelInstallBody.waiting out)old /\
 SourceParallelInstallTiming.Clock t1 /\
 SourceTypedRefModifyCall.Call(list nat)unit who(SourceParallelWaitCounters.callback t0 t1)countersBefore counterEvents countersAfter actual /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.scheduler out=SourceParallelInstallBody.scheduler s.
Theorem complete who s countersBefore counterValue t0 t1:
 SourceParallelWaitResources.Ready ds hash base gate jobs who s->
 SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex s)->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit who countersBefore->
 SourceParallelInstallTiming.Clock t1->exists out countersAfter,
 Run who s countersBefore t0 t1 out countersAfter /\ SourceParallelInstallBody.Resources ds hash base gate jobs who out /\
 SourceTypedRefProtocol.Good 0(SourceParallelInstallBody.waiting out) /\
 SourceTypedRefGetCall.Available(list nat)unit who countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros(Valid & Records & Release & WaitReady & (value & WaitGood) & MutexValid & Finite)Held CounterGood CounterReady Clock.
 destruct(SourceCommitMutexCalls.unlock who(SourceParallelInstallBody.mutex s)MutexValid Finite Held)
 as(mutexOut & Unlock & After & AfterFinite & Owner & Free).
 destruct(SourceTypedRefSwapCall.complete nat unit who 0(SourceParallelInstallBody.waiting s)value WaitGood WaitReady)
 as(resetEvents & waitOut & old & Swap & Bound & OutReady & OutGood).
 destruct(SourceParallelWaitCounters.complete who t0 t1 countersBefore counterValue CounterGood CounterReady)
 as(counterEvents & countersAfter & actual & Counters & AfterReady & AfterGood).
 exists(SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)waitOut mutexOut),countersAfter;split.
 - exists resetEvents,old,counterEvents,actual;split;[exact Unlock|split;[exact Swap|split;[exact Clock|split;[exact Counters|split;reflexivity]]]].
 - split;[|split;[exact OutGood|split;[exact AfterReady|eexists;exact AfterGood]]].
   split;[exact Valid|split;[exact Records|split;[exact Release|split;[exact OutReady|split;[exists 0;exact OutGood|split;[exact After|split;[exact AfterFinite|split;assumption]]]]]]].
Qed.
End Program.
End SourceParallelWaitFinish.
Print Assumptions SourceParallelWaitFinish.complete.
