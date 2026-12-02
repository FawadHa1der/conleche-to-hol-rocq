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
Unset Implicit Arguments.
Module SourceParallelRuntimeCommitInstallState.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete stride programs originPrefix origin acquiredPrefix acquired previous t0 ts te t1:
 0<parts->SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)originPrefix origin->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)acquiredPrefix acquired->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value acquired)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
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
 intros Parts OriginPrefix AcquiredPrefix Take Previous Idle Earlier Resources SelfAvailable CountersAvailable Clock0 ClockS ClockE Clock1.
 destruct(SourceParallelRuntimeSelfTimedState.complete mode fuel pins ds hash parts base gate jobs owner key stride programs originPrefix origin acquiredPrefix acquired previous ts te Parts OriginPrefix AcquiredPrefix Take Previous Idle Earlier Resources SelfAvailable ClockS ClockE)
 as(workVisits & worked & packet & next & timing & readVisits & readout & Worked & Read & WorkRun & Receipt & SelfGood & SelfReady & WorkFree & Retained & WorkStop & WorkCounters & LiveReturn & WorkIdle & WorkAvailable).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ AcquiredPrefix _ _ WorkRun)as(workPrefix & WorkPrefix & _).
 destruct(SourceParallelRuntimeDeferState.complete SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner stride programs workPrefix worked next WorkPrefix WorkFree Retained)
 as(deferVisits & deferred & DeferRun & DeferCall & DeferFree & Ready & QueueReturned & DeferLive & DeferStop & DeferSelf & DeferCounters & DeferPromises & DeferWorkers).
 destruct(SourceParallelRuntimeReferences.counters_initialized SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs stride programs acquiredPrefix acquired AcquiredPrefix)as[old Good].
 assert(DeferredGood:SourceTypedRefProtocol.Good old(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value deferred))by(rewrite DeferCounters,WorkCounters;exact Good).
 assert(DeferredAvailable:SourceTypedRefGetCall.Available(list nat)unit owner(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value deferred))by(rewrite DeferCounters,WorkCounters;exact CountersAvailable).
 destruct(SourceParallelRuntimeReferences.modify_counters SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner(SourceParallelCommitCounters.callback t0 t1)deferred old DeferredGood DeferredAvailable)
 as(counterVisits & after & counterEvents & counterValue & CounterRun & CounterCall & CounterAvailable & CounterGood & CounterCaller & CounterLive & CounterStop & CounterSelf).
 assert(CounterFrame:SourceParallelRuntimeCommitInstallControl.CounterFrame deferred after)by(unfold SourceParallelRuntimeCommitInstallControl.CounterFrame;repeat split;assumption).
 destruct(SourceParallelRetainedReceipt.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ _ _ key packet WorkRun DeferRun(or_introl Receipt))as(prefix & PrefixRun & PrefixReceipt).
 destruct(SourceParallelRetainedReceipt.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ _ _ key packet PrefixRun CounterRun(or_introl PrefixReceipt))as(visits & Actual & FinalReceipt).
 exists visits,after,packet,timing,counterValue,readVisits,readout;split.
 - eapply SourceParallelRuntimeCommitInstallControl.more;[eapply SourceParallelRuntimeCommitInstallControl.start;[reflexivity|exact Clock0]|].
   eapply SourceParallelRuntimeCommitInstallControl.more;[eapply SourceParallelRuntimeCommitInstallControl.work;[reflexivity|exact Worked|exact WorkRun|exact Receipt]|].
   eapply SourceParallelRuntimeCommitInstallControl.more;[eapply SourceParallelRuntimeCommitInstallControl.defer;[reflexivity|exact DeferCall|exact DeferRun]|].
   eapply SourceParallelRuntimeCommitInstallControl.more;[eapply SourceParallelRuntimeCommitInstallControl.stop;[reflexivity|exact Clock1]|].
   eapply SourceParallelRuntimeCommitInstallControl.more;[eapply SourceParallelRuntimeCommitInstallControl.counters;[reflexivity|exact CounterCall|exact CounterRun|exact CounterFrame]|constructor].
 - split;[exact Actual|split;[exact FinalReceipt|split;[exact Read|split]]].
   + rewrite CounterSelf,DeferSelf;exact SelfGood.
   + split;[exact CounterGood|split].
     * rewrite CounterSelf,DeferSelf;exact SelfReady.
     * split;[exact CounterAvailable|split;[rewrite CounterCaller;exact DeferFree|split;[rewrite CounterCaller;exact Ready|]]].
       split;[rewrite CounterStop,DeferStop;exact WorkStop|split].
       -- rewrite CounterLive,DeferLive;exact LiveReturn.
       -- rewrite CounterCaller;split.
          ++ rewrite DeferWorkers;exact WorkIdle.
          ++ rewrite DeferPromises;exact WorkAvailable.
Qed.
End Program.
End SourceParallelRuntimeCommitInstallState.
Print Assumptions SourceParallelRuntimeCommitInstallState.complete.
