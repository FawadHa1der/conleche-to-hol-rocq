(** Preserve the concrete installer re-entry facts through this literal
    runtime constructor. Existing execution and receipt relations are unchanged. *)
(** The concrete commit self-install sequence obtains statistics from
    its actual private reference, runs the marking-free claimed installer,
    and stores precisely the returned statistics in the same execution.
    Entry resources, earlier slots and actor availability remain task invariants. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeReferences SourceParallelRuntimeRetainedTimed
 SourceParallelRuntimeSelfTiming SourceParallelRuntimeTimedLive SourceParallelRuntimeAppend
 SourceParallelRetainedReceipt SourceParallelRetainedReceipt SourcePromiseRecordCall
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseCallerScheduler
 SourcePromiseInstallerResources SourcePromiseInstallerRetainedResources SourcePromiseLookupAvailable SourceParallelInstallBody
 SourceParallelInstallTiming SourceLiveMachine SourceLiveCommands SourceStats
 SourceTypedRefGetCall SourceTypedRefSwapCall SourceTypedRefProtocol.
Import ListNotations.
From ConLeche Require Import SourceParallelRuntimeRetainedTimedState.
Unset Implicit Arguments.
Module SourceParallelRuntimeSelfTimedState.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete stride programs originPrefix origin acquiredPrefix acquired previous ts te:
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
 SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->
 exists visits after packet next timing readVisits readout,
 SourceParallelRuntimeSelfTiming.Runs mode fuel pins ds hash parts base gate jobs owner key(SourceParallelRuntimeSelfTiming.state acquired SourceParallelRuntimeSelfTiming.Start)
 [SourceParallelRuntimeSelfTiming.ReadSelf;SourceParallelRuntimeSelfTiming.Install ts te;SourceParallelRuntimeSelfTiming.WriteSelf](SourceParallelRuntimeSelfTiming.state after(SourceParallelRuntimeSelfTiming.Done packet next)) /\
 SourceParallelRuntimeSelfTiming.Read mode fuel pins ds hash parts base gate jobs owner acquired readVisits readout timing /\
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs acquired visits after /\
 SourceParallelRetainedReceipt.Returned SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs visits key packet /\
 SourceTypedRefProtocol.Good(SourceStats.add timing key ts te)(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after) /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)owner=None /\
 SourcePromiseInstallerRetainedResources.Ready owner next(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after) /\
 SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value acquired /\ SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value acquired /\
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if SourceParallelRuntimeTimedLive.enabled acquired then SourceParallelRuntimeMixedLive.Done else previous)) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after))owner=SourcePromiseFinePhase.Idle /\
 SourcePromiseLookupAvailable.Before(S key)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)))).
Proof.
 intros Parts OriginPrefix AcquiredPrefix Take Previous Idle Earlier Resources Available StartClock EndClock.
 destruct(SourceParallelRuntimeReferences.self_initialized SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs stride programs acquiredPrefix acquired AcquiredPrefix)as[old Good].
 destruct(SourceParallelRuntimeReferences.get_self SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner acquired old Good Available)
 as(readVisits & readout & readEvents & timing & ReadRun & ReadCall & ReadAvailable & ReadGood & ReadCaller & ReadLive & ReadStop & ReadCounters).
 assert(Read:SourceParallelRuntimeSelfTiming.Read mode fuel pins ds hash parts base gate jobs owner acquired readVisits readout timing).
 { split;[exact ReadRun|split;[exists readEvents;exact ReadCall|unfold SourceParallelRuntimeSelfTiming.Frame;repeat split;assumption]]. }
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ AcquiredPrefix _ _ ReadRun)as(readPrefix & ReadPrefix & _).
 assert(ReadTake:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value readout)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))))by(rewrite ReadCaller;exact Take).
 assert(ReadPrevious:SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value readout)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return previous))by(rewrite ReadLive;exact Previous).
 assert(ReadIdle:SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value readout))owner=SourcePromiseFinePhase.Idle)by(rewrite ReadCaller;exact Idle).
 assert(ReadEarlier:SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value readout)))))by(rewrite ReadCaller;exact Earlier).
 assert(ReadResources:SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value readout))by(rewrite ReadCaller;exact Resources).
 destruct(SourceParallelRuntimeRetainedTimedState.complete mode fuel pins ds hash parts base gate jobs owner(SourceParallelRuntimeSelfTiming.lane readout)key stride programs originPrefix origin readPrefix readout previous timing ts te Parts OriginPrefix ReadPrefix ReadTake ReadPrevious ReadIdle ReadEarlier ReadResources StartClock EndClock)
 as(timedVisits & installed & packet & next & Timed & TimedRun & Receipt & Free & Ready & Stop & Self & Counters & LiveReturn & OutIdle & OutAvailable).
 destruct ReadGood as[last GoodRead].
 assert(InstalledGood:SourceTypedRefProtocol.Good last(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value installed))by(rewrite Self;exact GoodRead).
 assert(InstalledAvailable:SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value installed))by(rewrite Self;exact ReadAvailable).
 destruct(SourceParallelRuntimeReferences.set_self SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner(SourceStats.add timing key ts te)installed last InstalledGood InstalledAvailable)
 as(writeVisits & after & writeEvents & ignored & WriteRun & WriteCall & WriteAvailable & WriteGood & WriteCaller & WriteLive & WriteStop & WriteCounters).
 assert(Write:SourceParallelRuntimeSelfTiming.Write mode fuel pins ds hash parts base gate jobs owner installed writeVisits after(SourceStats.add timing key ts te)).
 { split;[exact WriteRun|split;[exists writeEvents,ignored;exact WriteCall|unfold SourceParallelRuntimeSelfTiming.Frame;repeat split;assumption]]. }
 destruct(SourceParallelRetainedReceipt.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ _ _ key packet ReadRun TimedRun(or_intror Receipt))as(prefix & PrefixRun & PrefixReceipt).
 destruct(SourceParallelRetainedReceipt.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ _ _ key packet PrefixRun WriteRun(or_introl PrefixReceipt))as(visits & Actual & FinalReceipt).
 exists visits,after,packet,next,timing,readVisits,readout;split.
 - eapply SourceParallelRuntimeSelfTiming.more;[eapply SourceParallelRuntimeSelfTiming.read;[reflexivity|exact Read]|].
   eapply SourceParallelRuntimeSelfTiming.more;[eapply SourceParallelRuntimeSelfTiming.install;[reflexivity|exact Timed|exact TimedRun|exact Receipt]|].
   eapply SourceParallelRuntimeSelfTiming.more;[eapply SourceParallelRuntimeSelfTiming.write;[reflexivity|exact Write]|constructor].
 - split;[exact Read|split;[exact Actual|split;[exact FinalReceipt|split;[exact WriteGood|split;[exact WriteAvailable|]]]]].
   split;[rewrite WriteCaller;exact Free|split;[rewrite WriteCaller;exact Ready|]].
   split;[rewrite WriteStop,Stop;exact ReadStop|split;[rewrite WriteCounters,Counters;exact ReadCounters|]].
   split.
   + rewrite WriteLive;unfold SourceParallelRuntimeTimedLive.enabled in *;rewrite ReadLive in LiveReturn;exact LiveReturn.
   + rewrite WriteCaller;split;assumption.
Qed.
End Program.
End SourceParallelRuntimeSelfTimedState.
Print Assumptions SourceParallelRuntimeSelfTimedState.complete.
