(** Private get, literal timed installation and private swap in source
    order. The statistics used by timing are the actual get reply; the
    swap invokes exactly timing's returned value. No correctness receipt
    or ambient runtime trace is included in this source control. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeSelfControl SourceParallelRuntimeSelfTiming
 SourceParallelRuntimeControlledTiming SourceParallelRuntimeAppend SourcePromiseCallerScheduler
 SourcePromiseRecordCall SourcePromiseFineHistory SourcePromiseFineSchedulerExecution SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledSelfTiming.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Executed before after packet continuation:=exists readout installed timing updated,
 SourceParallelRuntimeSelfControl.Read SourceParallelRuntimeMixedLive.Value owner before readout timing /\
 SourceParallelRuntimeControlledTiming.Executed mode fuel pins ds hash parts base gate jobs owner(SourceParallelRuntimeSelfTiming.lane readout)key readout timing installed updated packet continuation /\
 SourceParallelRuntimeSelfControl.Write SourceParallelRuntimeMixedLive.Value owner installed after updated.
Theorem actual origin before after packet continuation:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin) ->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))) ->
 Executed before after packet continuation -> exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix Claim(readout & installed & timing & updated & Read & Timed & Write).
 pose proof(SourceParallelRuntimeSelfControl.read_caller SourceParallelRuntimeMixedLive.Value owner _ _ _ Read)as ReadCaller.
 assert(Take:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value readout)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))).
 { rewrite ReadCaller;exact Claim. }
 destruct(SourceParallelRuntimeSelfControl.read_actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner _ _ _ Read)as[first First].
 destruct(SourceParallelRuntimeControlledTiming.actual mode fuel pins ds hash parts base gate jobs owner(SourceParallelRuntimeSelfTiming.lane readout)key origin readout timing installed updated packet continuation Prefix Take Timed)as[middle Middle].
 destruct(SourceParallelRuntimeSelfControl.write_actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner _ _ _ Write)as[last Last].
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Middle)as(joined & Joined & _).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Joined _ _ Last)as(visits & Actual & _).
 exists visits;exact Actual.
Qed.
Theorem packet_exact origin before after packet continuation final:
 0<parts -> key<length ds ->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin) ->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))) ->
 Executed before after packet continuation ->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)final ->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
  (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared final)))key.
Proof.
 intros Parts Bound Prefix Claim(readout & installed & timing & updated & Read & Timed & Write)Later.
 pose proof(SourceParallelRuntimeSelfControl.read_caller SourceParallelRuntimeMixedLive.Value owner _ _ _ Read)as ReadCaller.
 pose proof(SourceParallelRuntimeSelfControl.write_caller SourceParallelRuntimeMixedLive.Value owner _ _ _ Write)as WriteCaller.
 eapply SourceParallelRuntimeControlledTiming.packet_exact;[exact Parts|exact Bound|exact Prefix| |exact Timed|].
 - rewrite ReadCaller;exact Claim.
 - rewrite WriteCaller in Later;exact Later.
Qed.
End Program.
End SourceParallelRuntimeControlledSelfTiming.
Print Assumptions SourceParallelRuntimeControlledSelfTiming.actual.
Print Assumptions SourceParallelRuntimeControlledSelfTiming.packet_exact.
