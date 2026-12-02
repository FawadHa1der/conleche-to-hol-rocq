(** The actual acquisition control selects the successful self branch.
    Its failed peek and true claim supply the installer origin internally;
    a separate successful-Take certificate is no longer a theorem input.
    Task entry resources, clocks and enclosing full control remain explicit. *)
(** Construct the successful commit self-install branch in the common
    runtime. Actual private reads feed timing/statistics; the retained head
    is deferred before the ending outer clock and exact counter modification.
    Source acquisition, resources and availability remain entry obligations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeSelfTimedComplete SourceParallelRuntimeSelfTiming
 SourceParallelRuntimeCommitInstallControl SourceParallelRuntimeDefer SourceParallelRuntimeReferences
 SourceParallelRuntimeAppend SourceParallelRetainedReceipt SourceParallelCommitCounters
 SourceParallelInstallBody SourceParallelInstallTiming SourcePromiseRecordCall SourcePromiseCallerScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseLookupAvailable
 SourcePromiseInstallerResources SourceLiveMachine SourceLiveCommands SourceStats
 SourceTypedRefGetCall SourceTypedRefProtocol.
Import ListNotations.
From ConLeche Require Import SourceParallelRuntimeSelfTimedState SourceParallelRuntimeDeferState SourceParallelRuntimeTimedLive.
From ConLeche Require Import SourceParallelRuntimeAcquireOrigin SourceParallelRuntimeCommitInstallState SourcePromiseAcquirePrelude.
Unset Implicit Arguments.
Module SourceParallelRuntimeCommitAcquireSelf.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete stride programs beforePrefix before acquiredPrefix acquired previous t0 ts te t1:
 0<parts->SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)beforePrefix before->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)acquiredPrefix acquired->
 SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before)(SourcePromiseAcquirePrelude.Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))
 (SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value acquired)(SourcePromiseAcquirePrelude.Done SourcePromiseAcquirePrelude.SelfInstall))->
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value acquired)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return previous)->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value acquired))owner=SourcePromiseFinePhase.Idle->
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value acquired))))->
 SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value acquired)->
 SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value acquired)->
 SourceTypedRefGetCall.Available(list nat)unit owner(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value acquired)->
 SourceParallelInstallTiming.Clock t0->SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->SourceParallelInstallTiming.Clock t1->
 exists visits after packet timing counterValue readVisits readout,
 SourceParallelRuntimeCommitInstallControl.Runs mode fuel pins ds hash parts base gate jobs owner key(SourceParallelRuntimeCommitInstallControl.state acquired SourceParallelRuntimeCommitInstallControl.Start)
 [SourceParallelRuntimeCommitInstallControl.ClockRead t0;SourceParallelRuntimeCommitInstallControl.SelfInstall ts te;SourceParallelRuntimeCommitInstallControl.Defer;SourceParallelRuntimeCommitInstallControl.ClockRead t1;SourceParallelRuntimeCommitInstallControl.Counters](SourceParallelRuntimeCommitInstallControl.state after(SourceParallelRuntimeCommitInstallControl.Done packet)) /\
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs acquired visits after /\
 SourceParallelRetainedReceipt.Returned SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs visits key packet /\
 SourceParallelRuntimeSelfTiming.Read mode fuel pins ds hash parts base gate jobs owner acquired readVisits readout timing /\
 SourceTypedRefProtocol.Good(SourceStats.add timing key ts te)(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after) /\
 SourceTypedRefProtocol.Good(SourceParallelCommitCounters.update t0 t1 counterValue)(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value after) /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after) /\
 SourceTypedRefGetCall.Available(list nat)unit owner(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value after) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)owner=None /\
 SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after) /\
 SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value acquired /\
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if SourceParallelRuntimeTimedLive.enabled acquired then SourceParallelRuntimeMixedLive.Done else previous)) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after))owner=SourcePromiseFinePhase.Idle /\
 SourcePromiseLookupAvailable.Before(S key)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)))).
Proof.
 intros Parts BeforePrefix AcquiredPrefix Acquire Previous Idle Earlier Resources SelfAvailable CountersAvailable Clock0 ClockS ClockE Clock1.
 destruct(SourceParallelRuntimeAcquireOrigin.self SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key stride programs beforePrefix before acquired BeforePrefix Acquire)
 as(originPrefix & origin & OriginPrefix & Take).
 exact(SourceParallelRuntimeCommitInstallState.complete mode fuel pins ds hash parts base gate jobs owner key stride programs originPrefix origin acquiredPrefix acquired previous t0 ts te t1 Parts OriginPrefix AcquiredPrefix Take Previous Idle Earlier Resources SelfAvailable CountersAvailable Clock0 ClockS ClockE Clock1).
Qed.
End Program.
End SourceParallelRuntimeCommitAcquireSelf.
Print Assumptions SourceParallelRuntimeCommitAcquireSelf.complete.
