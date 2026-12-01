(** One shared effect state for scheduler/promises, all live-program
    actors, stop and the commit thread's two private references. This
    layer supplies projections from one execution, rather than accepting
    separately chosen shared traces. Source task control must still
    restrict when these primitive effects are issued. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFineSchedulerExecution SourcePromiseFineCommitState
 SourceLiveMachine SourceTypedRefProtocol SourceTypedRefHistory SourceStats.
Unset Implicit Arguments.
Module SourceParallelEffectMachine.
Module S:=SourcePromiseFineSchedulerExecution.
Module L:=SourceLiveMachine.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Section Result.
Context(T:Type).
Record State:=state{shared:S.State;live:L.State T;stop:P.State bool unit;
 self:P.State SourceStats.WStats unit;counters:P.State(list nat)unit}.
Definition commit s:=SourcePromiseFineCommitState.state(shared s)(L.live T(live s))(self s)(counters s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Step:State->State->Prop:=
 |scheduler:forall s out,S.Step mode fuel pins ds hash parts base gate jobs(shared s)out->
   Step s(state out(live s)(stop s)(self s)(counters s))
 |progress:forall s out,L.Step T(live s)out->Step s(state(shared s)out(stop s)(self s)(counters s))
 |stopping:forall s out event,H.Step bool unit(stop s)event out->Step s(state(shared s)(live s)out(self s)(counters s))
 |self_stats:forall s out event,H.Step SourceStats.WStats unit(self s)event out->Step s(state(shared s)(live s)(stop s)out(counters s))
 |counter:forall s out event,H.Step(list nat)unit(counters s)event out->Step s(state(shared s)(live s)(stop s)(self s)out).
Inductive Trace:State->list State->State->Prop:=
 |done:forall s,Trace s(s::nil)s
 |more:forall s mid visits out,Step s mid->Trace mid visits out->Trace s(s::visits)out.
End Program.
End Result.
End SourceParallelEffectMachine.
