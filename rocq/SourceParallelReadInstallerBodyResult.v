(** Packet meaning for a literal installer body at its actual current
    runtime state. This allows earlier live-status calls to have changed
    non-caller components without replacing them by an artificial frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeControlledInstall SourceParallelReadInstallerResult SourceParallelReadPublication
 SourceParallelReadCalls SourcePromiseAvailableInstallerHistory SourcePromiseAvailableTakeBound
 SourcePromiseClaimReadyInvariant SourcePromiseRecordCall SourcePromiseCallerScheduler SourcePromiseClaimAcquired
 SourcePromiseResolverControl SourcePromiseCallerGoodB SourcePromiseInstallerControlledTail
 SourcePromiseFineHistory SourceParallelInstallBody SourcePromiseFineSchedulerExecution.
Unset Implicit Arguments.
Module SourceParallelReadInstallerBodyResult.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem exact stride programs prefix beforeClaim before after packet continuation suffix final owner key:
 0<parts->
 SourcePromiseClaimReadyInvariant.Valid ds beforeClaim->
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state beforeClaim(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceParallelRuntimeControlledInstall.Body T mode fuel pins ds hash parts base gate jobs owner key before after packet continuation->
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs after suffix final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T final))))key.
Proof.
 intros Parts Origin Prefix Claim[Executed Frame]Later.
 pose proof(SourcePromiseAvailableTakeBound.actual mode fuel pins ds hash parts base gate jobs owner key beforeClaim _ Origin Claim)as Bound.
 destruct Executed as(computed & resolved & checked & result & good & Packet & Query & Phase & Resolver & Good & Tail).
 destruct(SourcePromiseAvailableInstallerHistory.checking mode fuel pins ds hash parts base gate jobs owner key
 beforeClaim(SourceParallelCallerMachine.caller T before)computed Origin Claim Query)as(Caller & Computed & Interleave & Held & Fresh).
 assert(ToChecked:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.caller T before)checked).
 { eapply SourcePromiseClaimAcquired.append;[exact Caller|].
   eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseResolverControl.actual mode fuel pins ds hash parts base gate jobs owner key result computed resolved Resolver Held)|].
   exact(SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs owner key result resolved checked Good). }
 destruct(SourceParallelReadInstallerResult.lift T mode fuel pins ds hash parts base gate jobs before checked ToChecked)as[checking Checked].
 destruct(SourceParallelReadCalls.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Checked)as[checkedPrefix CheckedPrefix].
 pose proof(SourcePromiseInstallerControlledTail.actual mode fuel pins ds hash parts base gate jobs owner key packet checked _ continuation Tail)as TailRun.
 destruct(SourceParallelReadInstallerResult.lift T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.scheduled T before checked)(SourceParallelCallerMachine.caller T after)TailRun)as[tailVisits TailTrace].
 change(SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.scheduled T before checked)tailVisits(SourceParallelCallerMachine.scheduled T before(SourceParallelCallerMachine.caller T after)))in TailTrace.
 rewrite <-Frame in TailTrace.
 destruct(SourceParallelReadCalls.append T mode fuel pins ds hash parts base gate jobs _ _ _ TailTrace _ _ Later)as[laterVisits LaterTrace].
 destruct Tail as(published & signalled & Publish & Signal & Release).
 eapply SourceParallelReadPublication.exact;[exact Parts|exact CheckedPrefix|exact Bound|exact Publish|exact LaterTrace].
Qed.
End Program.
End SourceParallelReadInstallerBodyResult.
Print Assumptions SourceParallelReadInstallerBodyResult.exact.
