(** The completed actual installer needs no separate declaration-index
    certificate: the real successful claim establishes that bound. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadInstallerResult SourceParallelReadClaimReady
 SourcePromiseAvailableTakeBound SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourcePromiseRecordCall SourcePromiseCallerScheduler SourcePromiseInstallerControlled
 SourcePromiseFineHistory SourceParallelInstallBody SourcePromiseFineSchedulerExecution.
Unset Implicit Arguments.
Module SourceParallelReadInstallerMeaning.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem exact stride programs prefix origin claimed after packet continuation suffix final owner key:
 0<parts->
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix origin->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key claimed after packet continuation->
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.scheduled T origin after)suffix final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T final))))key.
Proof.
 intros Parts Prefix Claim Executed Later.
 pose proof(SourceParallelReadClaimReady.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix origin Prefix)as Initialized.
 pose proof(SourcePromiseAvailableTakeBound.actual mode fuel pins ds hash parts base gate jobs owner key
 (SourceParallelCallerMachine.caller T origin)claimed Initialized Claim)as Bound.
 exact(SourceParallelReadInstallerResult.exact T mode fuel pins ds hash parts base gate jobs stride programs prefix origin claimed after packet continuation suffix final owner key Parts Bound Prefix Claim Executed Later).
Qed.
End Program.
End SourceParallelReadInstallerMeaning.
Print Assumptions SourceParallelReadInstallerMeaning.exact.
