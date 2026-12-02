(** The commit thread's private statistics read/timed-install/write path
    executes after locked scheduler reads. Packet correctness follows from
    the actual claim and timed body, including later runtime interleavings. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeSelfControl SourceParallelRuntimeSelfTiming
 SourceParallelRuntimeControlledSelfTiming SourceParallelReadTimedResult
 SourceParallelReadCalls SourcePromiseRecordCall SourcePromiseFineHistory SourcePromiseFineSchedulerExecution
 SourcePromiseCallerScheduler SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelReadSelfTimedResult.
Definition Value:=SourceParallelRuntimeMixedLive.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem exact stride programs originPrefix origin prefix before after packet continuation suffix final:
 0<parts->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)originPrefix origin->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceParallelRuntimeControlledSelfTiming.Executed mode fuel pins ds hash parts base gate jobs owner key before after packet continuation->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs after suffix final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller Value final))))key.
Proof.
 intros Parts Origin Prefix Claim(readout & installed & timing & updated & Read & Timed & Write)Later.
 pose proof(SourceParallelRuntimeSelfControl.read_caller Value owner _ _ _ Read)as ReadCaller.
 assert(Take:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value readout)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))).
 { rewrite ReadCaller;exact Claim. }
 destruct(SourceParallelRuntimeSelfControl.read_actual Value mode fuel pins ds hash parts base gate jobs owner _ _ _ Read)as[first First].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ First)as FirstRead.
 destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ FirstRead)as[readoutPrefix ReadoutPrefix].
 destruct(SourceParallelRuntimeSelfControl.write_actual Value mode fuel pins ds hash parts base gate jobs owner _ _ _ Write)as[last Last].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Last)as LastRead.
 destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ LastRead _ _ Later)as[laterVisits LaterTrace].
 exact(SourceParallelReadTimedResult.exact mode fuel pins ds hash parts base gate jobs owner(SourceParallelRuntimeSelfTiming.lane readout)key stride programs originPrefix origin readoutPrefix readout timing installed updated packet continuation laterVisits final Parts Origin ReadoutPrefix Take Timed LaterTrace).
Qed.
End Program.
End SourceParallelReadSelfTimedResult.
Print Assumptions SourceParallelReadSelfTimedResult.exact.
