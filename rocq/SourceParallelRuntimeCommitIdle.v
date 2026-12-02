(** Successful self-installation returns its own worker to Idle through
    the literal timed/private-statistics/deferral/counter sequence. *)
From ConLeche Require Import Syntax SourceParallelRuntimeControlledCommit SourceParallelRuntimeControlledSelfTiming
 SourceParallelRuntimeControlledTiming SourceParallelRuntimeControlledInstall SourceParallelRuntimeControlledLive
 SourceParallelRuntimeSelfControl SourceParallelRuntimeCounterControl SourcePromiseCallerControlledDefer
 SourceParallelCallerMachine SourceParallelRuntimeMixedLive SourcePromiseInstallerReturnedIdle
 SourcePromiseRecordCall SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution SourcePromiseFinePhase.
Unset Implicit Arguments.
Module SourceParallelRuntimeCommitIdle.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem returned origin before after packet:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)
  (SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceParallelRuntimeControlledCommit.Executed mode fuel pins ds hash parts base gate jobs owner key before after packet->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after))owner=SourcePromiseFinePhase.Idle.
Proof.
 intros Prefix Claim(installed & deferred & next & t0 & t1 & values & Clock0 & Install & Defer & Clock1 & Counter).
 rewrite(SourceParallelRuntimeCounterControl.caller SourceParallelRuntimeMixedLive.Value owner t0 t1 _ _ _ Counter).
 destruct Defer as[[Defer DeferFrame]Attached];rewrite DeferFrame;change(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value installed))owner=SourcePromiseFinePhase.Idle).
 destruct Install as(readout & timed & timing & updated & Read & Timed & Write).
 rewrite(SourceParallelRuntimeSelfControl.write_caller SourceParallelRuntimeMixedLive.Value owner _ _ _ Write).
 destruct Timed as(ts & te & begun & body & Start & Begin & [Body Frame] & End & Idle & Stats).
 rewrite(SourceParallelRuntimeControlledLive.caller owner _ _ _ _ Idle).
 eapply SourcePromiseInstallerReturnedIdle.returned;[exact Prefix| |exact Body].
 rewrite(SourceParallelRuntimeControlledLive.caller owner _ _ _ _ Begin).
 rewrite(SourceParallelRuntimeSelfControl.read_caller SourceParallelRuntimeMixedLive.Value owner _ _ _ Read);exact Claim.
Qed.
End Program.
End SourceParallelRuntimeCommitIdle.
Print Assumptions SourceParallelRuntimeCommitIdle.returned.
