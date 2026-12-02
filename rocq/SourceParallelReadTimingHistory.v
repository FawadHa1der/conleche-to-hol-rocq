(** Lift the literal clock/live/install/clock/live control path after a
    locked-read runtime prefix. The original timed-body controls supply
    neither a generic runtime trace nor packet correctness. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeReadMachine SourceParallelReadCalls SourceParallelReadInstallerHistory
 SourceParallelRuntimeControlledTiming SourceParallelRuntimeControlledLive SourceParallelRuntimeMixedLive
 SourcePromiseCallerScheduler SourcePromiseRecordCall SourceLiveCommands.
Unset Implicit Arguments.
Module SourceParallelReadTimingHistory.
Definition Value:=SourceParallelRuntimeMixedLive.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner lane key:nat).
Theorem actual stride programs prefix origin before timing after finalStats packet continuation:
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix origin->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceParallelRuntimeControlledTiming.Executed mode fuel pins ds hash parts base gate jobs owner lane key before timing after finalStats packet continuation->
 exists visits,SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix Claim(ts & te & begun & installed & StartClock & Begin & Body & EndClock & Idle & Stats).
 pose proof(SourceParallelRuntimeControlledLive.caller owner _ _ _ _ Begin)as BeginCaller.
 change(SourceParallelCallerMachine.caller Value begun=SourceParallelCallerMachine.caller Value before)in BeginCaller.
 assert(Take:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value begun)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))).
 { rewrite BeginCaller;exact Claim. }
 destruct(SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate jobs owner _ _ _ _ Begin)as[first First].
 destruct(SourceParallelReadInstallerHistory.actual mode fuel pins ds hash parts base gate jobs owner key Value stride programs prefix origin begun installed packet continuation Prefix Take Body)as[middle Middle].
 destruct(SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate jobs owner _ _ _ _ Idle)as[last Last].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ First)as FirstRead.
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Last)as LastRead.
 destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ FirstRead _ _ Middle)as[joined Joined].
 exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Joined _ _ LastRead).
Qed.
End Program.
End SourceParallelReadTimingHistory.
Print Assumptions SourceParallelReadTimingHistory.actual.
