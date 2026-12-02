(** Exact installTimed order around the controlled installer: clock,
    optional live begin, installer, clock, optional live idle, stats update.
    The controls supply neither a generic runtime trace nor packet meaning. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeControlledInstall SourceParallelRuntimeControlledLive SourceParallelRuntimeTimedLive
 SourceParallelRuntimeMixedLive SourceParallelRuntimeAppend SourcePromiseCallerScheduler
 SourcePromiseRecordCall SourcePromiseClaimAcquired SourcePromiseInstallerControlledHistory
 SourceParallelInstallTiming SourceParallelInstallBody SourcePromiseFineHistory
 SourcePromiseFineSchedulerExecution SourceLiveCommands SourceStats.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledTiming.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner lane key:nat).
Definition Executed before timing after finalStats packet continuation:=exists ts te begun installed,
 SourceParallelInstallTiming.Clock ts /\
 SourceParallelRuntimeControlledLive.Guarded owner(SourceParallelRuntimeTimedLive.enabled before)(SourceLiveCommands.begin lane key ts)before begun /\
 SourceParallelRuntimeControlledInstall.Body SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key begun installed packet continuation /\
 SourceParallelInstallTiming.Clock te /\
 SourceParallelRuntimeControlledLive.Guarded owner(SourceParallelRuntimeTimedLive.enabled before)(SourceLiveCommands.idle lane)installed after /\
 finalStats=SourceStats.add timing key ts te.
Theorem actual origin before timing after finalStats packet continuation:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin) ->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))) ->
 Executed before timing after finalStats packet continuation -> exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix Claim(ts & te & begun & installed & StartClock & Begin & Body & EndClock & Idle & Stats).
 pose proof(SourceParallelRuntimeControlledLive.caller owner _ _ _ _ Begin)as BeginCaller.
 assert(Take:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value begun)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))).
 { rewrite BeginCaller;exact Claim. }
 destruct(SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate jobs owner _ _ _ _ Begin)as[first First].
 destruct(SourceParallelRuntimeControlledInstall.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key origin begun installed packet continuation Prefix Take Body)as[middle Middle].
 destruct(SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate jobs owner _ _ _ _ Idle)as[last Last].
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Middle)as(joined & Joined & _).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Joined _ _ Last)as(visits & Actual & _).
 exists visits;exact Actual.
Qed.
Theorem packet_exact origin before timing after finalStats packet continuation final:
 0<parts -> key<length ds ->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin) ->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))) ->
 Executed before timing after finalStats packet continuation ->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)final ->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
  (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared final)))key.
Proof.
 intros Parts Bound Prefix Claim(ts & te & begun & installed & StartClock & Begin & [Body Attached] & EndClock & Idle & Stats)Later.
 pose proof(SourceParallelRuntimeControlledLive.caller owner _ _ _ _ Begin)as BeginCaller.
 pose proof(SourceParallelRuntimeControlledLive.caller owner _ _ _ _ Idle)as EndCaller.
 eapply SourcePromiseInstallerControlledHistory.packet_exact;[exact Parts|exact Bound|exact Prefix| |exact Body|].
 - rewrite BeginCaller;exact Claim.
 - rewrite EndCaller in Later;exact Later.
Qed.
End Program.
End SourceParallelRuntimeControlledTiming.
Print Assumptions SourceParallelRuntimeControlledTiming.actual.
Print Assumptions SourceParallelRuntimeControlledTiming.packet_exact.
