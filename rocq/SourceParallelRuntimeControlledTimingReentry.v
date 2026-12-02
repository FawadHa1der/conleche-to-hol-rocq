(** Construct clock/live/install/clock/live timing from one initialized
    runtime and successful claim. All packet and frame properties are
    derived from the retained controls, without a returned-value premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeControlledInstall SourceParallelRuntimeControlledInstallReentry SourceParallelRuntimeTimedLive SourceParallelRuntimeControlledTiming
 SourceParallelRuntimeMixedLive SourceParallelRuntimeLiveProgress SourceParallelRuntimeAppend SourceParallelRuntimeControlledLive
 SourcePromiseRecordCall SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseCallerScheduler
 SourcePromiseInstallerResources SourcePromiseInstallerRetainedResources SourcePromiseLookupAvailable SourceParallelInstallBody SourcePromiseFineHistory
 SourceParallelInstallTiming SourceLiveMachine SourceLiveCommands SourceStats SourceLiveProgramBounds.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledTimingReentry.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner lane key:nat).
Theorem complete stride programs originPrefix origin acquiredPrefix acquired previous timing ts te:
 0<parts->SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)originPrefix origin->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)acquiredPrefix acquired->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value acquired)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value acquired)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return previous)->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value acquired))owner=SourcePromiseFinePhase.Idle->
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value acquired))))->
 SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value acquired)->
 SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->
 exists visits after packet next,
 SourceParallelRuntimeControlledTiming.Executed mode fuel pins ds hash parts base gate jobs owner lane key acquired timing after(SourceStats.add timing key ts te)packet next /\
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs acquired visits after /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after))))key /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)owner=None /\ SourcePromiseInstallerRetainedResources.Ready owner next(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after) /\
 SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value acquired /\
 SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value acquired /\
 SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value acquired /\
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if SourceParallelRuntimeTimedLive.enabled acquired then SourceParallelRuntimeMixedLive.Done else previous)) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after))owner=SourcePromiseFinePhase.Idle /\
 SourcePromiseLookupAvailable.Before(S key)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)))).
Proof.
 intros Parts OriginPrefix AcquiredPrefix Take Previous Idle Earlier Resources StartClock EndClock.
 destruct(SourceParallelRuntimeControlledLive.complete mode fuel pins ds hash parts base gate jobs owner
  (SourceParallelRuntimeTimedLive.enabled acquired)(SourceLiveCommands.begin lane key ts)stride programs acquiredPrefix acquired previous AcquiredPrefix Previous(SourceLiveProgramBounds.begin _ _ lane key ts))
 as(begun & BeginGuard & BeginReturn).
 destruct(SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate jobs owner _ _ _ _ BeginGuard)as[beginVisits BeginRun].
 pose proof(SourceParallelRuntimeControlledLive.caller owner _ _ _ _ BeginGuard)as BegunCaller.
 assert(TakeBegun:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value begun)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))).
 { rewrite BegunCaller;exact Take. }
 assert(BegunIdle:SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value begun))owner=SourcePromiseFinePhase.Idle)by(rewrite BegunCaller;exact Idle).
 assert(BegunEarlier:SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value begun)))))by(rewrite BegunCaller;exact Earlier).
 assert(BegunResources:SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value begun))by(rewrite BegunCaller;exact Resources).
 destruct(SourceParallelRuntimeControlledInstallReentry.complete SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key stride programs originPrefix origin begun Parts OriginPrefix TakeBegun BegunIdle BegunEarlier BegunResources)
 as(bodyVisits & installed & packet & next & cell & BodyRun & Executed & Free & Ready & Meaning & At & Stored & SchedulerReturn & Live & Stop & Self & Counters & OutIdle & OutAvailable).
 assert(Body:SourceParallelRuntimeControlledInstall.Body SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key begun installed packet next).
 { split;[exact Executed|].
   unfold SourceParallelCallerMachine.scheduled;rewrite <-Live,<-Stop,<-Self,<-Counters.
   destruct installed;reflexivity. }
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ AcquiredPrefix _ _ BeginRun)as(begunPrefix & BegunPrefix & _).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ BegunPrefix _ _ BodyRun)as(installedPrefix & InstalledPrefix & _).
 assert(InstalledReturn:SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value installed)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if SourceParallelRuntimeTimedLive.enabled acquired then SourceParallelRuntimeMixedLive.Done else previous))).
 { rewrite Live;exact BeginReturn. }
 destruct(SourceParallelRuntimeControlledLive.complete mode fuel pins ds hash parts base gate jobs owner
  (SourceParallelRuntimeTimedLive.enabled acquired)(SourceLiveCommands.idle lane)stride programs installedPrefix installed _ InstalledPrefix InstalledReturn(SourceLiveProgramBounds.idle _ _ lane))
 as(after & IdleGuard & Returned).
 destruct(SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate jobs owner _ _ _ _ IdleGuard)as[idleVisits IdleRun].
 pose proof(SourceParallelRuntimeControlledLive.caller owner _ _ _ _ IdleGuard)as FinalCaller.
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ BeginRun _ _ BodyRun)as(prefix & PrefixRun & _).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ PrefixRun _ _ IdleRun)as(visits & Actual & _).
 exists visits,after,packet,next;split.
 - exists ts,te,begun,installed;split;[exact StartClock|split;[exact BeginGuard|split;[exact Body|split;[exact EndClock|split;[exact IdleGuard|reflexivity]]]]].
 - split;[exact Actual|split;[rewrite FinalCaller;exact Meaning|]].
   split;[rewrite FinalCaller;exact Free|split;[rewrite FinalCaller;exact Ready|]].
   pose proof(SourceParallelRuntimeControlledLive.frame owner _ _ _ _ BeginGuard)as BeginFrame.
   pose proof(SourceParallelRuntimeControlledLive.frame owner _ _ _ _ IdleGuard)as IdleFrame.
   assert(BeginStop:SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value begun=SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value acquired)by(rewrite BeginFrame;reflexivity).
   assert(BeginSelf:SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value begun=SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value acquired)by(rewrite BeginFrame;reflexivity).
   assert(BeginCounters:SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value begun=SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value acquired)by(rewrite BeginFrame;reflexivity).
   assert(EndStop:SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value installed)by(rewrite IdleFrame;reflexivity).
   assert(EndSelf:SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value installed)by(rewrite IdleFrame;reflexivity).
   assert(EndCounters:SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value installed)by(rewrite IdleFrame;reflexivity).
   split;[rewrite EndStop,Stop;exact BeginStop|split;[rewrite EndSelf,Self;exact BeginSelf|split;[rewrite EndCounters,Counters;exact BeginCounters|]]].
   split;[destruct(SourceParallelRuntimeTimedLive.enabled acquired);exact Returned|rewrite FinalCaller;split;assumption].
Qed.
End Program.
End SourceParallelRuntimeControlledTimingReentry.
Print Assumptions SourceParallelRuntimeControlledTimingReentry.complete.
