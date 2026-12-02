(** Preserve the concrete installer re-entry facts through this literal
    runtime constructor. Existing execution and receipt relations are unchanged. *)
(** Complete literal timing with the actual optional release head
    retained until the enclosing worker or commit caller uses it. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeRetainedInstall SourceParallelRuntimeTimedLive SourceParallelRuntimeRetainedTimedControl
 SourceParallelRuntimeMixedLive SourceParallelRuntimeFramedLive SourceParallelRuntimeAppend SourceParallelRetainedReceipt
 SourcePromiseRecordCall SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseCallerScheduler
 SourcePromiseInstallerResources SourcePromiseInstallerRetainedResources SourcePromiseLookupAvailable SourceParallelInstallBody SourceParallelRetainedReceipt
 SourceParallelInstallTiming SourceLiveMachine SourceLiveCommands SourceStats.
Import ListNotations.
From ConLeche Require Import SourceParallelRuntimeRetainedInstallState.
Unset Implicit Arguments.
Module SourceParallelRuntimeRetainedTimedState.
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
 SourceParallelRuntimeRetainedTimedControl.Runs mode fuel pins ds hash parts base gate jobs owner lane key(SourceParallelRuntimeRetainedTimedControl.state acquired timing SourceParallelRuntimeRetainedTimedControl.Start)
 [SourceParallelRuntimeRetainedTimedControl.ClockRead ts;SourceParallelRuntimeRetainedTimedControl.LiveBegin;SourceParallelRuntimeRetainedTimedControl.InstallBody;SourceParallelRuntimeRetainedTimedControl.ClockRead te;SourceParallelRuntimeRetainedTimedControl.LiveIdle]
 (SourceParallelRuntimeRetainedTimedControl.state after(SourceStats.add timing key ts te)(SourceParallelRuntimeRetainedTimedControl.Done packet next)) /\
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs acquired visits after /\
 SourceParallelRetainedReceipt.Returned SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs visits key packet /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)owner=None /\ SourcePromiseInstallerRetainedResources.Ready owner next(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after) /\
 SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value acquired /\
 SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value acquired /\
 SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value acquired /\
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if SourceParallelRuntimeTimedLive.enabled acquired then SourceParallelRuntimeMixedLive.Done else previous)) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after))owner=SourcePromiseFinePhase.Idle /\
 SourcePromiseLookupAvailable.Before(S key)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after)))).
Proof.
 intros Parts OriginPrefix AcquiredPrefix Take Previous Idle Earlier Resources StartClock EndClock.
 destruct(SourceParallelRuntimeTimedLive.begin_complete mode fuel pins ds hash parts base gate jobs owner lane key ts stride programs acquiredPrefix acquired previous AcquiredPrefix Previous)
 as(beginVisits & begun & BeginGuard & BeginRun & BeginFrame & BeginReturn).
 pose proof(proj1 BeginFrame)as BegunCaller.
 assert(TakeBegun:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value begun)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))).
 { rewrite BegunCaller;exact Take. }
 assert(BegunIdle:SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value begun))owner=SourcePromiseFinePhase.Idle)by(rewrite BegunCaller;exact Idle).
 assert(BegunEarlier:SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value begun)))))by(rewrite BegunCaller;exact Earlier).
 assert(BegunResources:SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value begun))by(rewrite BegunCaller;exact Resources).
 destruct(SourceParallelRuntimeRetainedInstallState.complete SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key stride programs originPrefix origin begun Parts OriginPrefix TakeBegun BegunIdle BegunEarlier BegunResources)
 as(bodyVisits & installed & packet & next & cell & BodyRun & Receipt & Executed & Free & Ready & Meaning & At & Stored & SchedulerReturn & Live & Stop & Self & Counters & OutIdle & OutAvailable).
 assert(Body:SourceParallelRuntimeRetainedTimedControl.Body mode fuel pins ds hash parts base gate jobs owner key begun bodyVisits installed packet next).
 { split;[exact BodyRun|split;[exact Receipt|split;[exact Executed|split;[exact SchedulerReturn|split;[exact Live|split;[exact Stop|split;assumption]]]]]]. }
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ AcquiredPrefix _ _ BeginRun)as(begunPrefix & BegunPrefix & _).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ BegunPrefix _ _ BodyRun)as(installedPrefix & InstalledPrefix & _).
 assert(InstalledReturn:SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value installed)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if SourceParallelRuntimeTimedLive.enabled acquired then SourceParallelRuntimeMixedLive.Done else previous))).
 { rewrite Live;exact BeginReturn. }
 destruct(SourceParallelRuntimeTimedLive.idle_complete mode fuel pins ds hash parts base gate jobs owner(SourceParallelRuntimeTimedLive.enabled acquired)lane stride programs installedPrefix installed _ InstalledPrefix InstalledReturn)
 as(idleVisits & after & IdleGuard & IdleRun & IdleFrame & Returned).
 pose proof(proj1 IdleFrame)as FinalCaller.
 destruct(SourceParallelRetainedReceipt.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ _ _ key packet BeginRun BodyRun(or_intror Receipt))as(prefix & PrefixRun & PrefixReceipt).
 destruct(SourceParallelRetainedReceipt.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ _ _ key packet PrefixRun IdleRun(or_introl PrefixReceipt))as(visits & Actual & FinalReceipt).
 exists visits,after,packet,next;split.
 - eapply SourceParallelRuntimeRetainedTimedControl.more;[eapply SourceParallelRuntimeRetainedTimedControl.start;[reflexivity|exact StartClock]|].
   eapply SourceParallelRuntimeRetainedTimedControl.more;[eapply SourceParallelRuntimeRetainedTimedControl.begin;[reflexivity|exact BeginGuard]|].
   eapply SourceParallelRuntimeRetainedTimedControl.more;[eapply SourceParallelRuntimeRetainedTimedControl.install;[reflexivity|exact Body]|].
   eapply SourceParallelRuntimeRetainedTimedControl.more;[eapply SourceParallelRuntimeRetainedTimedControl.stop;[reflexivity|exact EndClock]|].
   eapply SourceParallelRuntimeRetainedTimedControl.more;[eapply SourceParallelRuntimeRetainedTimedControl.idle;[reflexivity|exact IdleGuard]|constructor].
 - split;[exact Actual|split;[exact FinalReceipt|]].
   split;[rewrite FinalCaller;exact Free|split;[rewrite FinalCaller;exact Ready|]].
   destruct BeginFrame as[_[BeginStop[BeginSelf[BeginCounters OtherBegin]]]].
   destruct IdleFrame as[_[EndStop[EndSelf[EndCounters OtherEnd]]]].
   split;[rewrite EndStop,Stop;exact BeginStop|split;[rewrite EndSelf,Self;exact BeginSelf|split;[rewrite EndCounters,Counters;exact BeginCounters|]]].
   split.
   + destruct(SourceParallelRuntimeTimedLive.enabled acquired);exact Returned.
   + rewrite FinalCaller;split;assumption.
Qed.
End Program.
End SourceParallelRuntimeRetainedTimedState.
Print Assumptions SourceParallelRuntimeRetainedTimedState.complete.
