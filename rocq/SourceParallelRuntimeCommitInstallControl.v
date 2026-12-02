(** The successful commit self-install branch in source order: outer
    clock, private statistics read/timed retained installation/write, optional
    deferRecord, outer clock, and the literal counter callback. Each effect
    is selected by this control rather than a result-producing callback. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeSelfTiming SourceParallelRuntimeAppend
 SourceParallelRetainedReceipt SourceParallelInstallBody SourceParallelInstallTiming
 SourceParallelCommitCounters SourcePromiseCallerPhysical SourceSchedulerQueueActorCommitDefer
 SourceTypedRefModifyCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeCommitInstallControl.
Inductive Phase:=Start|Working(t0:nat)|Deferring(t0:nat)(packet:SourceParallelInstallBody.Packet)(next:option nat)
 |Stopping(t0:nat)(packet:SourceParallelInstallBody.Packet)|Counting(t0 t1:nat)(packet:SourceParallelInstallBody.Packet)
 |Done(packet:SourceParallelInstallBody.Packet).
Record State:=state{runtime:SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value;phase:Phase}.
Inductive Event:=ClockRead(now:nat)|SelfInstall(ts te:nat)|Defer|Counters.
Definition CounterFrame before after:=SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before /\
 SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before /\ SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value before /\ SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value before.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Inductive Step:State->Event->State->Prop:=
 |start:forall s t0,phase s=Start->SourceParallelInstallTiming.Clock t0->Step s(ClockRead t0)(state(runtime s)(Working t0))
 |work:forall s t0 ts te visits after packet next,phase s=Working t0->
 SourceParallelRuntimeSelfTiming.Runs mode fuel pins ds hash parts base gate jobs owner key(SourceParallelRuntimeSelfTiming.state(runtime s)SourceParallelRuntimeSelfTiming.Start)
 [SourceParallelRuntimeSelfTiming.ReadSelf;SourceParallelRuntimeSelfTiming.Install ts te;SourceParallelRuntimeSelfTiming.WriteSelf](SourceParallelRuntimeSelfTiming.state after(SourceParallelRuntimeSelfTiming.Done packet next))->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(runtime s)visits after->
 SourceParallelRetainedReceipt.Returned SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs visits key packet->
 Step s(SelfInstall ts te)(state after(Deferring t0 packet next))
 |defer:forall s t0 packet next visits after,phase s=Deferring t0 packet next->
 SourceSchedulerQueueActorCommitDefer.Call SourceParallelInstallBody.Packet hash base gate ds jobs owner next
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value(runtime s)))(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after))->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(runtime s)visits after->
 Step s Defer(state after(Stopping t0 packet))
 |stop:forall s t0 t1 packet,phase s=Stopping t0 packet->SourceParallelInstallTiming.Clock t1->
 Step s(ClockRead t1)(state(runtime s)(Counting t0 t1 packet))
 |counters:forall s t0 t1 packet visits events after actual,phase s=Counting t0 t1 packet->
 SourceTypedRefModifyCall.Call(list nat)unit owner(SourceParallelCommitCounters.callback t0 t1)(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value(runtime s))events(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value after)actual->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(runtime s)visits after->CounterFrame(runtime s)after->
 Step s Counters(state after(Done packet)).
Inductive Runs:State->list Event->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Theorem actual_one before event after:Step before event after->exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(runtime before)visits(runtime after).
Proof.
 intro Run;destruct Run;cbn[runtime].
 - exists[runtime s];constructor.
 - exists visits;exact H1.
 - exists visits;exact H1.
 - exists[runtime s];constructor.
 - exists visits;exact H1.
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
End SourceParallelRuntimeCommitInstallControl.
Print Assumptions SourceParallelRuntimeCommitInstallControl.actual.
