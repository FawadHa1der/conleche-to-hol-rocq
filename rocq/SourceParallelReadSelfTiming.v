(** The commit thread's private statistics read/timed-install/write path
    executes after locked scheduler reads. Packet correctness follows from
    the actual claim and timed body, including later runtime interleavings. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeSelfControl SourceParallelRuntimeSelfTiming
 SourceParallelRuntimeControlledSelfTiming SourceParallelReadTimingHistory
 SourceParallelReadCalls SourcePromiseRecordCall SourcePromiseFineHistory SourcePromiseFineSchedulerExecution
 SourcePromiseCallerScheduler SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelReadSelfTiming.
Definition Value:=SourceParallelRuntimeMixedLive.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem actual stride programs prefix origin before after packet continuation:
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix origin->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceParallelRuntimeControlledSelfTiming.Executed mode fuel pins ds hash parts base gate jobs owner key before after packet continuation->exists visits,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix Claim(readout & installed & timing & updated & Read & Timed & Write).
 pose proof(SourceParallelRuntimeSelfControl.read_caller Value owner _ _ _ Read)as ReadCaller.
 assert(Take:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value readout)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))).
 { rewrite ReadCaller;exact Claim. }
 destruct(SourceParallelRuntimeSelfControl.read_actual Value mode fuel pins ds hash parts base gate jobs owner _ _ _ Read)as[first First].
 destruct(SourceParallelReadTimingHistory.actual mode fuel pins ds hash parts base gate jobs owner(SourceParallelRuntimeSelfTiming.lane readout)key stride programs prefix origin readout timing installed updated packet continuation Prefix Take Timed)as[middle Middle].
 destruct(SourceParallelRuntimeSelfControl.write_actual Value mode fuel pins ds hash parts base gate jobs owner _ _ _ Write)as[last Last].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ First)as FirstRead.
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Last)as LastRead.
 destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ FirstRead _ _ Middle)as[joined Joined].
 exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Joined _ _ LastRead).
Qed.
End Program.
End SourceParallelReadSelfTiming.
Print Assumptions SourceParallelReadSelfTiming.actual.
