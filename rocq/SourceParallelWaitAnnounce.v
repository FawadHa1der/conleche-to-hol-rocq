(** The slow waitDone entry reads its clock, announces k+1 through
    the actual reference swap, and acquires the actual commit mutex.
    Shared scheduler records and promises are retained exactly. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources
 SourceParallelInstallTiming SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefSwapCall
 SourceCommitMutexCalls SourceCommitSignalMutex SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceParallelWaitAnnounce.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Run who key s time out:=SourceParallelInstallTiming.Clock time /\ exists events old,
 SourceTypedRefSwapCall.Call nat unit who(S key)(SourceParallelInstallBody.waiting s)events(SourceParallelInstallBody.waiting out)old /\
 SourceCommitMutexCalls.Lock who(SourceParallelInstallBody.mutex s)(SourceParallelInstallBody.mutex out) /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.scheduler out=SourceParallelInstallBody.scheduler s.
Theorem complete who key s time:
 SourceParallelWaitResources.Ready ds hash base gate jobs who s->
 SourceCommitSignalMutex.Free who(SourceParallelInstallBody.mutex s)->SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex s)=None->
 SourceParallelInstallTiming.Clock time->exists out,
 Run who key s time out /\ SourceParallelWaitResources.Ready ds hash base gate jobs who out /\
 SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex out) /\
 SourceTypedRefProtocol.Good(S key)(SourceParallelInstallBody.waiting out).
Proof.
 intros(Valid & Records & Release & WaitReady & (value & WaitGood) & MutexValid & Finite)Free Owner Clock.
 destruct(SourceTypedRefSwapCall.complete nat unit who(S key)(SourceParallelInstallBody.waiting s)value WaitGood WaitReady)
 as(events & waitOut & old & Swap & Bound & OutReady & OutGood).
 destruct(SourceCommitMutexCalls.lock who(SourceParallelInstallBody.mutex s)MutexValid Finite Free Owner)
 as(mutexOut & Locked & After & AfterFinite & Held).
 exists(SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)waitOut mutexOut);split.
 - split;[exact Clock|exists events,old;split;[exact Swap|split;[exact Locked|split;reflexivity]]].
 - split;[|split;[exact Held|exact OutGood]].
   split;[exact Valid|split;[exact Records|split;[exact Release|split;[exact OutReady|split;[exists(S key);exact OutGood|split;assumption]]]]].
Qed.
End Program.
End SourceParallelWaitAnnounce.
Print Assumptions SourceParallelWaitAnnounce.complete.
