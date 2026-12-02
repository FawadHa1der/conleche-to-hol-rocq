(** Literal installTimed control over the common runtime. The body is
    the concrete computed installer with its actual record receipt and
    scheduler return; there is no body-result callback. Clock replies are
    explicit external observations, and worker statistics are a local value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeTimedLive SourceParallelRuntimeAppend
 SourceParallelCallerReceipt SourceParallelInstallBody SourcePromiseInstallerComputed
 SourceSchedulerQueueActorState SourcePromiseCallerPhysical SourceDeferredCallerProgram
 SourceParallelInstallTiming SourceLiveCommands SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeTimedControl.
Inductive Phase:=Start|Starting(ts:nat)|Installing(ts:nat)(active:bool)
 |Stopping(ts:nat)(active:bool)(packet:SourceParallelInstallBody.Packet)(next:option nat)
 |Idling(ts te:nat)(active:bool)(packet:SourceParallelInstallBody.Packet)(next:option nat)
 |Done(packet:SourceParallelInstallBody.Packet)(next:option nat).
Record State:=state{runtime:SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value;stats:SourceStats.WStats;phase:Phase}.
Inductive Event:=ClockRead(now:nat)|LiveBegin|InstallBody|LiveIdle.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner lane key:nat).
Definition Body before visits after packet continuation:=
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceParallelCallerReceipt.Returned SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs visits key packet /\
 SourcePromiseInstallerComputed.Executed mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before)(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after) /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after))owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return continuation) /\
 SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before /\ SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value before /\ SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value before /\ SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value before.
Inductive Step:State->Event->State->Prop:=
 |start:forall s ts,phase s=Start->SourceParallelInstallTiming.Clock ts->
 Step s(ClockRead ts)(state(runtime s)(stats s)(Starting ts))
 |begin:forall s ts visits out,phase s=Starting ts->
 SourceParallelRuntimeTimedLive.Guarded mode fuel pins ds hash parts base gate jobs owner(SourceParallelRuntimeTimedLive.enabled(runtime s))(SourceLiveCommands.begin lane key ts)(runtime s)visits out->
 Step s LiveBegin(state out(stats s)(Installing ts(SourceParallelRuntimeTimedLive.enabled(runtime s))))
 |install:forall s ts active visits out packet next,phase s=Installing ts active->Body(runtime s)visits out packet next->
 Step s InstallBody(state out(stats s)(Stopping ts active packet next))
 |stop:forall s ts te active packet next,phase s=Stopping ts active packet next->SourceParallelInstallTiming.Clock te->
 Step s(ClockRead te)(state(runtime s)(stats s)(Idling ts te active packet next))
 |idle:forall s ts te active packet next visits out,phase s=Idling ts te active packet next->
 SourceParallelRuntimeTimedLive.Guarded mode fuel pins ds hash parts base gate jobs owner active(SourceLiveCommands.idle lane)(runtime s)visits out->
 Step s LiveIdle(state out(SourceStats.add(stats s)key ts te)(Done packet next)).
Inductive Runs:State->list Event->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Theorem actual_one before event after:Step before event after->exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(runtime before)visits(runtime after).
Proof.
 intro Run;destruct Run;cbn[runtime].
 - exists[runtime s];constructor.
 - exists visits;eapply SourceParallelRuntimeTimedLive.actual;exact H0.
 - exists visits;exact(proj1 H0).
 - exists[runtime s];constructor.
 - exists visits;eapply SourceParallelRuntimeTimedLive.actual;exact H0.
Qed.
Theorem actual before events after:Runs before events after->exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(runtime before)visits(runtime after).
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH].
 - exists[runtime s];constructor.
 - destruct(actual_one s event mid First)as[prefix StartRun];destruct IH as[suffix EndRun].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ StartRun _ _ EndRun)as(joined & Actual & _);exists joined;exact Actual.
Qed.
End Program.
End SourceParallelRuntimeTimedControl.
Print Assumptions SourceParallelRuntimeTimedControl.actual.
