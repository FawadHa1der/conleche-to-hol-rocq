(** One common execution now also carries the pending-record discipline.
    Actual caller steps, live programs, stop and private commit references
    coexist; the old shared effect trace is derived from this execution.
    Enclosing task PCs still must restrict primitive command selection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourceParallelEffectMachine SourceParallelEffectInitial SourceParallelEffectProjection
 SourceLiveMachine SourceLiveCommands SourceTypedRefProtocol SourceTypedRefHistory SourceStats SourcePromiseSelfTimed.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelCallerMachine.
Section Result.
Context(T:Type).
Record State:=state{caller:SourcePromiseCallerScheduler.State;live:SourceLiveMachine.State T;stop:SourceTypedRefProtocol.State bool unit;
 self:SourceTypedRefProtocol.State SourceStats.WStats unit;counters:SourceTypedRefProtocol.State(list nat)unit}.
Definition effect s:=SourceParallelEffectMachine.state T(SourcePromiseCallerScheduler.shared(caller s))(live s)(stop s)(self s)(counters s).
Definition scheduled s out:=state out(live s)(stop s)(self s)(counters s).
Lemma same s:scheduled s(caller s)=s.
Proof. destruct s;reflexivity. Qed.
Definition initial ds hash base gate jobs stride programs:=
 let old:=SourceParallelEffectInitial.initial T ds hash base gate jobs stride programs in
 state(SourcePromiseCallerScheduler.initial ds hash base gate jobs)(SourceParallelEffectMachine.live T old)(SourceParallelEffectMachine.stop T old)(SourceParallelEffectMachine.self T old)(SourceParallelEffectMachine.counters T old).
Lemma initial_effect ds hash base gate jobs stride programs:
 effect(initial ds hash base gate jobs stride programs)=SourceParallelEffectInitial.initial T ds hash base gate jobs stride programs.
Proof. reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Step:State->State->Prop:=
 |scheduler:forall s out,SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(caller s)out->Step s(scheduled s out)
 |progress:forall s out,SourceLiveMachine.Step T(live s)out->Step s(state(caller s)out(stop s)(self s)(counters s))
 |stopping:forall s out event,SourceTypedRefHistory.Step bool unit(stop s)event out->Step s(state(caller s)(live s)out(self s)(counters s))
 |self_stats:forall s out event,SourceTypedRefHistory.Step SourceStats.WStats unit(self s)event out->Step s(state(caller s)(live s)(stop s)out(counters s))
 |counter:forall s out event,SourceTypedRefHistory.Step(list nat)unit(counters s)event out->Step s(state(caller s)(live s)(stop s)(self s)out).
Inductive Trace:State->list State->State->Prop:=done:forall s,Trace s[s]s|more:forall s mid visits out,Step s mid->Trace mid visits out->Trace s(s::visits)out.
Theorem caller_one before after:Step before after->caller after=caller before \/ SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(caller before)(caller after).
Proof. intro Run;destruct Run;try(left;reflexivity);right;exact H. Qed.
Theorem callers before visits after:Trace before visits after->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(caller before)(caller after).
Proof.
 intro Run;induction Run;[constructor|].
 destruct(caller_one _ _ H)as[Same|Actual];[rewrite<-Same;exact IHRun|eapply SourcePromiseCallerScheduler.more;[exact Actual|exact IHRun]].
Qed.
Theorem lift before after:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after->forall s,caller s=before->
 exists visits,Trace s visits(scheduled s after).
Proof.
 intro Run;induction Run as[before|before middle after First Rest IH];intros s Caller.
 - rewrite<-Caller,same;exists[s];constructor.
 - destruct(IH(scheduled s middle)eq_refl)as[visits Tail];exists(s::visits);eapply more.
   + apply scheduler;rewrite Caller;exact First.
   + exact Tail.
Qed.
End Program.
End Result.
End SourceParallelCallerMachine.
