(** A literal timed installer publishes the computed checker packet at
    every later extended-runtime endpoint. Initialized histories and the
    actual successful claim supply all index and evaluation invariants. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeControlledTiming SourceParallelRuntimeControlledLive SourceParallelRuntimeMixedLive
 SourceParallelReadInstallerBodyResult SourceParallelReadClaimReady SourceParallelReadCalls
 SourcePromiseRecordCall SourcePromiseFineHistory SourceParallelInstallBody
 SourcePromiseFineSchedulerExecution SourcePromiseCallerScheduler.
Unset Implicit Arguments.
Module SourceParallelReadTimedResult.
Definition Value:=SourceParallelRuntimeMixedLive.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner lane key:nat).
Theorem exact stride programs originPrefix origin prefix before timing after finalStats packet continuation suffix final:
 0<parts->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)originPrefix origin->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceParallelRuntimeControlledTiming.Executed mode fuel pins ds hash parts base gate jobs owner lane key before timing after finalStats packet continuation->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs after suffix final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller Value final))))key.
Proof.
 intros Parts Origin Prefix Claim(ts & te & begun & installed & StartClock & Begin & Body & EndClock & Idle & Stats)Later.
 pose proof(SourceParallelReadClaimReady.initialized Value mode fuel pins ds hash parts base gate jobs stride programs originPrefix origin Origin)as Initialized.
 pose proof(SourceParallelRuntimeControlledLive.caller owner _ _ _ _ Begin)as SameCaller.
 change(SourceParallelCallerMachine.caller Value begun=SourceParallelCallerMachine.caller Value before)in SameCaller.
 assert(Take:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller Value begun)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))).
 { rewrite SameCaller;exact Claim. }
 destruct(SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate jobs owner _ _ _ _ Begin)as[first First].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ First)as FirstRead.
 destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ FirstRead)as[begunPrefix BegunPrefix].
 destruct(SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate jobs owner _ _ _ _ Idle)as[last Last].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Last)as LastRead.
 destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ LastRead _ _ Later)as[laterVisits LaterTrace].
 exact(SourceParallelReadInstallerBodyResult.exact Value mode fuel pins ds hash parts base gate jobs stride programs begunPrefix
 (SourceParallelCallerMachine.caller Value origin)begun installed packet continuation laterVisits final owner key Parts Initialized BegunPrefix Take Body LaterTrace).
Qed.
End Program.
End SourceParallelReadTimedResult.
Print Assumptions SourceParallelReadTimedResult.exact.
