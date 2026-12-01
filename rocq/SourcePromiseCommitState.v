(** Ordered commit carries the actual shared state and all caller-owned
    references from one acquisition to the next. Each acquisition also
    has its complete shared effect trace, including worker interleavings. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFullAcquire SourcePromiseSchedulerExecution SourceParallelInstallBody
 SourceLiveReferenceWrites SourceTypedRefProtocol SourceStats.
Unset Implicit Arguments.
Module SourcePromiseCommitState.
Module S:=SourcePromiseSchedulerExecution.
Record State:=state{shared:S.State;live:SourceLiveReferenceWrites.State;
 self:SourceTypedRefProtocol.State SourceStats.WStats unit;
 counters:SourceTypedRefProtocol.State(list nat)unit}.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Acquire key before visits after packet:=exists selfPacket t0 ts te t1,
 S.Trace mode fuel pins ds hash parts base gate jobs(shared before)visits(shared after) /\
 SourcePromiseFullAcquire.Call mode fuel pins ds hash parts base gate jobs key selfPacket
 (S.body(shared before))(live before)(self before)(counters before)t0 ts te t1
 (S.body(shared after))(live after)(self after)(counters after)(Some packet).
End Program.
End SourcePromiseCommitState.
