(** Construct the successful commit self-install branch in the common
    runtime. Actual private reads feed timing/statistics; the retained head
    is deferred before the ending outer clock and exact counter modification.
    Source acquisition, resources and availability remain entry obligations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledSelfTiming SourceParallelRuntimeCounterControl SourceParallelRuntimeSelfControl SourcePromiseFineHistory SourceParallelRuntimeSelfTiming
 SourceParallelRuntimeControlledCommit SourceParallelRuntimeDefer SourceParallelRuntimeReferences
 SourceParallelRuntimeAppend SourceParallelRetainedReceipt SourceParallelCommitCounters
 SourceParallelInstallBody SourceParallelInstallTiming SourcePromiseRecordCall SourcePromiseCallerScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseLookupAvailable
 SourcePromiseInstallerResources SourceLiveMachine SourceLiveCommands SourceStats
 SourceTypedRefGetCall SourceTypedRefProtocol.
Import ListNotations.
From ConLeche Require Import SourceParallelRuntimeControlledSelfComplete SourceParallelRuntimeControlledDefer SourceParallelRuntimeTimedLive.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledCommitComplete.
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
 exists visits after packet timing counterValue readout,
 SourceParallelRuntimeControlledCommit.Executed mode fuel pins ds hash parts base gate jobs owner key acquired after packet /\
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs acquired visits after /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after))))key /\
 SourceParallelRuntimeSelfControl.Read SourceParallelRuntimeMixedLive.Value owner acquired readout timing /\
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
 destruct(SourceParallelRuntimeControlledSelfComplete.complete mode fuel pins ds hash parts base gate jobs owner key stride programs originPrefix origin acquiredPrefix acquired previous ts te Parts OriginPrefix AcquiredPrefix Take Previous Idle Earlier Resources SelfAvailable ClockS ClockE)
 as(workVisits & worked & packet & next & timing & readout & Worked & Read & WorkRun & Meaning & SelfGood & SelfReady & WorkFree & Retained & WorkStop & WorkCounters & LiveReturn & WorkIdle & WorkAvailable).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ AcquiredPrefix _ _ WorkRun)as(workPrefix & WorkPrefix & _).
 destruct(SourceParallelRuntimeControlledDefer.complete SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner stride programs workPrefix worked next WorkPrefix WorkFree Retained)
 as(deferVisits & deferred & DeferRun & DeferCall & DeferFree & Ready & QueueReturned & DeferLive & DeferStop & DeferSelf & DeferCounters & DeferPromises & DeferWorkers).
 destruct(SourceParallelRuntimeReferences.counters_initialized SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs stride programs acquiredPrefix acquired AcquiredPrefix)as[old Good].
 assert(DeferredGood:SourceTypedRefProtocol.Good old(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value deferred))by(rewrite DeferCounters,WorkCounters;exact Good).
 assert(DeferredAvailable:SourceTypedRefGetCall.Available(list nat)unit owner(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value deferred))by(rewrite DeferCounters,WorkCounters;exact CountersAvailable).
 destruct(SourceParallelRuntimeCounterControl.complete SourceParallelRuntimeMixedLive.Value owner t0 t1 deferred old DeferredGood DeferredAvailable)
 as(after & counterValue & CounterCall & CounterAvailable & CounterGood).
 destruct(SourceParallelRuntimeCounterControl.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner t0 t1 deferred after counterValue CounterCall)as[counterVisits CounterRun].
 pose proof(SourceParallelRuntimeCounterControl.caller SourceParallelRuntimeMixedLive.Value owner t0 t1 deferred after counterValue CounterCall)as CounterCaller.
 destruct(SourceParallelRuntimeCounterControl.frame SourceParallelRuntimeMixedLive.Value owner t0 t1 deferred after counterValue CounterCall)as[CounterLive[CounterStop CounterSelf]].
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ WorkRun _ _ DeferRun)as(joined & Joined & _).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Joined _ _ CounterRun)as(visits & Actual & _).
 exists visits,after,packet,timing,counterValue,readout;split.
 - exists worked,deferred,next,t0,t1,counterValue;split;[exact Clock0|split;[exact Worked|split;[exact DeferCall|split;[exact Clock1|exact CounterCall]]]].
 - split;[exact Actual|split;[rewrite CounterCaller,DeferPromises;exact Meaning|split;[exact Read|split]]].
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
End SourceParallelRuntimeControlledCommitComplete.
Print Assumptions SourceParallelRuntimeControlledCommitComplete.complete.
