(** The literal self-install branch of commit keeps its original clocks,
    private statistics, deferred continuation and counter update. Actual
    execution and later packet meaning extend across locked-read prefixes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledCommit SourceParallelRuntimeControlledDefer
 SourceParallelRuntimeCounterControl SourceParallelReadSelfTimedResult SourceParallelReadCalls
 SourcePromiseRecordCall SourcePromiseFineHistory SourcePromiseFineSchedulerExecution
 SourcePromiseCallerScheduler SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelReadCommitResult.
Definition Value:=SourceParallelRuntimeMixedLive.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem exact stride programs originPrefix origin prefix before after packet suffix final:
 0<parts->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)originPrefix origin->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceParallelRuntimeControlledCommit.Executed mode fuel pins ds hash parts base gate jobs owner key before after packet->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs after suffix final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller Value final))))key.
Proof.
 intros Parts Origin Prefix Take(installed & deferred & next & t0 & t1 & values & Clock0 & Install & Defer & Clock1 & Counter)Later.
 destruct(SourceParallelRuntimeControlledDefer.actual Value mode fuel pins ds hash parts base gate jobs owner installed deferred next Defer)as[middle Middle].
 destruct(SourceParallelRuntimeCounterControl.actual Value mode fuel pins ds hash parts base gate jobs owner t0 t1 deferred after values Counter)as[last Last].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Middle)as MiddleRead.
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Last)as LastRead.
 destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ MiddleRead _ _ LastRead)as[joined Joined].
 destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Joined _ _ Later)as[laterVisits LaterTrace].
 exact(SourceParallelReadSelfTimedResult.exact mode fuel pins ds hash parts base gate jobs owner key stride programs originPrefix origin prefix before installed packet next laterVisits final Parts Origin Prefix Take Install LaterTrace).
Qed.
End Program.
End SourceParallelReadCommitResult.
Print Assumptions SourceParallelReadCommitResult.exact.
