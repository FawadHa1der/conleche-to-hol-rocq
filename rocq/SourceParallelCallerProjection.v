(** The existing common effect execution, including live interleavings,
    is a checked projection of the caller-disciplined machine. Every endpoint
    remains represented, and source helper identity follows from initialization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourceParallelEffectMachine SourceParallelEffectInitial SourceParallelEffectProjection
 SourceLiveMachine SourceLiveCommands SourceTypedRefProtocol SourceTypedRefHistory SourceStats SourcePromiseSelfTimed.
Import ListNotations.
Unset Implicit Arguments.
From ConLeche Require Import SourceParallelCallerMachine.
Module SourceParallelCallerProjection.
Section Result.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem one before after:SourceParallelCallerMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 SourceParallelCallerMachine.effect T after=SourceParallelCallerMachine.effect T before \/ SourceParallelEffectMachine.Step T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.effect T before)(SourceParallelCallerMachine.effect T after).
Proof.
 intro Run;destruct Run as[s out Call|s out Live|s out event Stop|s out event Self|s out event Counter].
 - destruct(SourcePromiseCallerScheduler.projected mode fuel pins ds hash parts base gate jobs _ _ Call)as[Same|Actual].
   + left;unfold SourceParallelCallerMachine.effect,SourceParallelCallerMachine.scheduled;cbn[SourceParallelCallerMachine.caller SourceParallelCallerMachine.live SourceParallelCallerMachine.stop SourceParallelCallerMachine.self SourceParallelCallerMachine.counters];rewrite Same;reflexivity.
   + right;apply SourceParallelEffectMachine.scheduler;eapply SourcePromiseClaimedScheduler.actual;exact Actual.
 - right;apply SourceParallelEffectMachine.progress;exact Live.
 - right;eapply SourceParallelEffectMachine.stopping;exact Stop.
 - right;eapply SourceParallelEffectMachine.self_stats;exact Self.
 - right;eapply SourceParallelEffectMachine.counter;exact Counter.
Qed.
Lemma first before visits after:SourceParallelEffectMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->In before visits.
Proof. intro Run;destruct Run;left;reflexivity. Qed.
Theorem history before visits after:SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->exists projected,
 SourceParallelEffectMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.effect T before)projected(SourceParallelCallerMachine.effect T after) /\
 (forall endpoint,In endpoint visits->In(SourceParallelCallerMachine.effect T endpoint)projected).
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH].
 - exists[SourceParallelCallerMachine.effect T s];split;[constructor|intros endpoint[Equal|Impossible];[subst endpoint;left;reflexivity|contradiction]].
 - destruct IH as[projected[Trace Retained]];destruct(one _ _ First)as[Same|Step].
   + exists projected;split;[rewrite<-Same;exact Trace|].
     intros endpoint[Equal|Inside];[subst endpoint;rewrite<-Same;eapply first;exact Trace|apply Retained;exact Inside].
   + exists(SourceParallelCallerMachine.effect T s::projected);split;[eapply SourceParallelEffectMachine.more;[exact Step|exact Trace]|].
     intros endpoint[Equal|Inside];[subst endpoint;left;reflexivity|right;apply Retained;exact Inside].
Qed.
Theorem helper stride programs visits after:
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 SourcePromiseSelfTimed.caller(SourceLiveMachine.live T(SourceParallelCallerMachine.live T after))=(if 0<?stride then jobs else 0).
Proof.
 intro Run;destruct(history _ _ _ Run)as[projected[Actual Members]].
 exact(SourceParallelEffectInitial.caller T mode fuel pins ds hash parts base gate jobs stride programs projected(SourceParallelCallerMachine.effect T after)Actual).
Qed.
End Result.
End SourceParallelCallerProjection.
