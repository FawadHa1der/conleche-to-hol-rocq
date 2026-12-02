(** The literal self-install branch of commit keeps its original clocks,
    private statistics, deferred continuation and counter update. Actual
    execution and later packet meaning extend across locked-read prefixes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledCommit SourceParallelRuntimeControlledDefer
 SourceParallelRuntimeCounterControl SourceParallelReadSelfTiming SourceParallelReadCalls
 SourcePromiseRecordCall SourcePromiseFineHistory SourcePromiseFineSchedulerExecution
 SourcePromiseCallerScheduler SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelReadCommit.
Definition Value:=SourceParallelRuntimeMixedLive.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem actual stride programs prefix origin before after packet:
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix origin->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceParallelRuntimeControlledCommit.Executed mode fuel pins ds hash parts base gate jobs owner key before after packet->exists visits,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix Take(installed & deferred & next & t0 & t1 & values & Clock0 & Install & Defer & Clock1 & Counter).
 destruct(SourceParallelReadSelfTiming.actual mode fuel pins ds hash parts base gate jobs owner key stride programs prefix origin before installed packet next Prefix Take Install)as[first First].
 destruct(SourceParallelRuntimeControlledDefer.actual Value mode fuel pins ds hash parts base gate jobs owner installed deferred next Defer)as[middle Middle].
 destruct(SourceParallelRuntimeCounterControl.actual Value mode fuel pins ds hash parts base gate jobs owner t0 t1 deferred after values Counter)as[last Last].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Middle)as MiddleRead.
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Last)as LastRead.
 destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ MiddleRead)as[joined Joined].
 exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Joined _ _ LastRead).
Qed.
End Program.
End SourceParallelReadCommit.
Print Assumptions SourceParallelReadCommit.actual.
