(** Literal successful commit control: outer clock, private self-install,
    optional retained-head deferral, outer clock and exact counter callback.
    Runtime histories and packet correctness are consequences of this order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledSelfTiming SourceParallelRuntimeControlledDefer
 SourceParallelRuntimeCounterControl SourceParallelRuntimeAppend SourceParallelInstallTiming
 SourcePromiseCallerScheduler SourcePromiseClaimAcquired SourcePromiseRecordCall SourcePromiseFineHistory
 SourcePromiseFineSchedulerExecution SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledCommit.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Executed before after packet:=exists installed deferred next t0 t1 values,
 SourceParallelInstallTiming.Clock t0 /\
 SourceParallelRuntimeControlledSelfTiming.Executed mode fuel pins ds hash parts base gate jobs owner key before installed packet next /\
 SourceParallelRuntimeControlledDefer.Call SourceParallelRuntimeMixedLive.Value ds hash base gate jobs owner installed deferred next /\
 SourceParallelInstallTiming.Clock t1 /\
 SourceParallelRuntimeCounterControl.Call SourceParallelRuntimeMixedLive.Value owner t0 t1 deferred after values.
Theorem actual origin before after packet:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 Executed before after packet->exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix Take(installed & deferred & next & t0 & t1 & values & Clock0 & Install & Defer & Clock1 & Counter).
 destruct(SourceParallelRuntimeControlledSelfTiming.actual mode fuel pins ds hash parts base gate jobs owner key origin before installed packet next Prefix Take Install)as[first First].
 destruct(SourceParallelRuntimeControlledDefer.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner installed deferred next Defer)as[middle Middle].
 destruct(SourceParallelRuntimeCounterControl.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner t0 t1 deferred after values Counter)as[last Last].
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Middle)as(joined & Joined & _).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Joined _ _ Last)as(visits & Actual & _).
 exists visits;exact Actual.
Qed.
Theorem packet_exact origin before after packet final:
 0<parts->key<length ds->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 Executed before after packet->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
  (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared final)))key.
Proof.
 intros Parts Bound Prefix Take(installed & deferred & next & t0 & t1 & values & Clock0 & Install & Defer & Clock1 & Counter)Later.
 pose proof(SourceParallelRuntimeCounterControl.caller SourceParallelRuntimeMixedLive.Value owner t0 t1 _ _ _ Counter)as CounterCaller.
 destruct(SourceParallelRuntimeControlledDefer.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner installed deferred next Defer)as[visits Run].
 pose proof(SourceParallelRuntimeMachine.callers SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Run)as Called.
 rewrite CounterCaller in Later.
 eapply SourceParallelRuntimeControlledSelfTiming.packet_exact;[exact Parts|exact Bound|exact Prefix|exact Take|exact Install|].
 eapply SourcePromiseClaimAcquired.append;[exact Called|exact Later].
Qed.
End Program.
End SourceParallelRuntimeControlledCommit.
Print Assumptions SourceParallelRuntimeControlledCommit.actual.
Print Assumptions SourceParallelRuntimeControlledCommit.packet_exact.
