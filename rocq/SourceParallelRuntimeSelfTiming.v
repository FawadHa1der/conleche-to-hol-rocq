(** The commit helper reads its own statistics before installTimed and
    writes the returned statistics afterwards. The lane is the literal last
    live-array index, distinct from the logical actor. Each reference operation
    is an actual shared-runtime trace, not a supplied statistics result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeRetainedTimedControl SourceParallelRuntimeAppend
 SourceParallelRetainedReceipt SourceParallelInstallBody SourceTypedRefGetCall SourceTypedRefSwapCall SourceStats
 SourceLiveMachine SourceLiveReferenceWrites.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeSelfTiming.
Definition lane(s:SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value):=length(SourceLiveReferenceWrites.current(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value s)))-1.
Definition Frame before after:=SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before /\
 SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before /\ SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.stop SourceParallelRuntimeMixedLive.Value before /\ SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value before.
Inductive Phase:=Start|Installing(timing:SourceStats.WStats)
 |Storing(packet:SourceParallelInstallBody.Packet)(next:option nat)(updated:SourceStats.WStats)
 |Done(packet:SourceParallelInstallBody.Packet)(next:option nat).
Record State:=state{runtime:SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value;phase:Phase}.
Inductive Event:=ReadSelf|Install(ts te:nat)|WriteSelf.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Read before visits after value:=SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after /\
 (exists events,SourceTypedRefGetCall.Call SourceStats.WStats unit owner(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value before)events(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after)value) /\ Frame before after.
Definition Write before visits after value:=SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after /\
 (exists events old,SourceTypedRefSwapCall.Call SourceStats.WStats unit owner value(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value before)events(SourceParallelCallerMachine.self SourceParallelRuntimeMixedLive.Value after)old) /\ Frame before after.
Inductive Step:State->Event->State->Prop:=
 |read:forall s visits after timing,phase s=Start->Read(runtime s)visits after timing->
 Step s ReadSelf(state after(Installing timing))
 |install:forall s timing ts te visits after packet next,phase s=Installing timing->
 SourceParallelRuntimeRetainedTimedControl.Runs mode fuel pins ds hash parts base gate jobs owner(lane(runtime s))key(SourceParallelRuntimeRetainedTimedControl.state(runtime s)timing SourceParallelRuntimeRetainedTimedControl.Start)
 [SourceParallelRuntimeRetainedTimedControl.ClockRead ts;SourceParallelRuntimeRetainedTimedControl.LiveBegin;SourceParallelRuntimeRetainedTimedControl.InstallBody;SourceParallelRuntimeRetainedTimedControl.ClockRead te;SourceParallelRuntimeRetainedTimedControl.LiveIdle]
 (SourceParallelRuntimeRetainedTimedControl.state after(SourceStats.add timing key ts te)(SourceParallelRuntimeRetainedTimedControl.Done packet next))->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(runtime s)visits after->
 SourceParallelRetainedReceipt.Returned SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs visits key packet->
 Step s(Install ts te)(state after(Storing packet next(SourceStats.add timing key ts te)))
 |write:forall s packet next timing visits after,phase s=Storing packet next timing->Write(runtime s)visits after timing->
 Step s WriteSelf(state after(Done packet next)).
Inductive Runs:State->list Event->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Theorem actual_one before event after:Step before event after->exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(runtime before)visits(runtime after).
Proof.
 intro Run;destruct Run;cbn[runtime].
 - exists visits;exact(proj1 H0).
 - exists visits;exact H1.
 - exists visits;exact(proj1 H0).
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
End SourceParallelRuntimeSelfTiming.
Print Assumptions SourceParallelRuntimeSelfTiming.actual.
