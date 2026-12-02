(** Compose a literal claim and completed installer with the extended
    runtime. The published packet is justified by actual evaluation and
    remains correct through subsequent runtime interleavings. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeReadMachine SourceParallelReadCalls SourceParallelReadClaimReady
 SourcePromiseAvailableInstallerHistory SourceParallelReadPublication SourcePromiseCallerScheduler
 SourcePromiseRecordCall SourcePromiseClaimAcquired SourcePromiseInstallerControlled
 SourcePromiseInstallerControlledTail SourcePromiseResolverControl SourcePromiseCallerGoodB
 SourcePromiseFineSchedulerExecution SourcePromiseFineHistory SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelReadInstallerResult.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma lift before after:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.caller T before)after->
 exists visits,SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits(SourceParallelCallerMachine.scheduled T before after).
Proof.
 intro Run;destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Run before eq_refl)as[visits Actual].
 exists visits;apply(SourceParallelRuntimeReadMachine.included T mode fuel pins ds hash parts base gate jobs).
 exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Actual).
Qed.
Theorem actual stride programs prefix origin claimed after packet continuation owner key:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix origin->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key claimed after packet continuation->
 exists visits,SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs origin visits(SourceParallelCallerMachine.scheduled T origin after).
Proof.
 intros Prefix Claim Executed;apply lift.
 pose proof(SourceParallelReadClaimReady.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix origin Prefix)as Initialized.
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Claim)|].
 exact(SourcePromiseAvailableInstallerHistory.caller_actual mode fuel pins ds hash parts base gate jobs owner key
 (SourceParallelCallerMachine.caller T origin)claimed after packet continuation Initialized Claim Executed).
Qed.
Theorem exact stride programs prefix origin claimed after packet continuation suffix final owner key:
 0<parts->key<length ds->
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix origin->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key claimed after packet continuation->
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.scheduled T origin after)suffix final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T final))))key.
Proof.
 intros Parts Bound Prefix Claim(computed & resolved & checked & result & good & Packet & Query & Phase & Resolver & Good & Tail)Later.
 pose proof(SourceParallelReadClaimReady.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix origin Prefix)as Initialized.
 destruct(SourcePromiseAvailableInstallerHistory.checking mode fuel pins ds hash parts base gate jobs owner key
 (SourceParallelCallerMachine.caller T origin)claimed computed Initialized Claim Query)as(Caller & Computed & Interleave & Held & Fresh).
 assert(ToChecked:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.caller T origin)checked).
 { eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Claim)|].
   eapply SourcePromiseClaimAcquired.append;[exact Caller|].
   eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseResolverControl.actual mode fuel pins ds hash parts base gate jobs owner key result computed resolved Resolver Held)|].
   exact(SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs owner key result resolved checked Good). }
 destruct(lift origin checked ToChecked)as[beforePublication ActualChecked].
 destruct(SourceParallelReadCalls.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ ActualChecked)as[checkedPrefix CheckedPrefix].
 pose proof(SourcePromiseInstallerControlledTail.actual mode fuel pins ds hash parts base gate jobs owner key packet checked after continuation Tail)as TailRun.
 destruct(lift(SourceParallelCallerMachine.scheduled T origin checked)after TailRun)as[tailVisits TailTrace].
 change(SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.scheduled T origin checked)tailVisits(SourceParallelCallerMachine.scheduled T origin after))in TailTrace.
 destruct(SourceParallelReadCalls.append T mode fuel pins ds hash parts base gate jobs _ _ _ TailTrace _ _ Later)as[laterVisits LaterTrace].
 destruct Tail as(published & signalled & Publish & Signal & Release).
 eapply SourceParallelReadPublication.exact;[exact Parts|exact CheckedPrefix|exact Bound|exact Publish|exact LaterTrace].
Qed.
End Program.
End SourceParallelReadInstallerResult.
Print Assumptions SourceParallelReadInstallerResult.actual.
Print Assumptions SourceParallelReadInstallerResult.exact.
