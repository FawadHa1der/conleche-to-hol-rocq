(** Lift the literal completed installer control path after an actual claim
    into the extended runtime. Checking consumes its actual query/foreign
    instruction history; no all-earlier-slots availability or generic
    runtime-trace certificate is required as an installer-body premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall
 SourcePromiseClaimReadyInvariant SourcePromiseAvailableTakeFresh SourcePromiseAvailableFreshClaim
 SourcePromiseCallerChecking SourcePromiseClaimedInterleave SourcePromiseForeignScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseClaimedPhase SourcePromiseClaimAcquired
 SourcePromiseInstallerControlled SourcePromiseResolverControl SourcePromiseCallerGoodB
 SourcePromiseInstallerControlledTail SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeReadMachine SourceParallelReadClaimReady SourceParallelRuntimeControlledInstall.
Unset Implicit Arguments.
Module SourceParallelReadInstallerHistory.
Module C:=SourcePromiseCallerScheduler.
Module V:=SourcePromiseClaimReadyInvariant.
Module M:=SourceParallelCallerMachine.
Module R:=SourceParallelRuntimeReadMachine.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner key:nat).
Theorem checking before claimed computed:
 V.Valid ds before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseCallerChecking.Runs mode fuel pins ds hash parts base gate jobs owner key claimed computed->
 C.Runs mode fuel pins ds hash parts base gate jobs claimed computed /\ V.Valid ds computed /\
 SourcePromiseClaimedInterleave.Runs mode fuel pins ds hash parts base gate jobs owner(C.shared claimed)(C.shared computed) /\
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(C.shared computed))owner key /\
 SourcePromiseAvailableFreshClaim.Fresh key(C.shared computed).
Proof.
 intros Prefix Call Query.
 destruct(SourcePromiseAvailableTakeFresh.actual mode fuel pins ds hash parts base gate jobs owner key before claimed Prefix Call)as[Held Fresh].
 assert(Claimed:V.Valid ds claimed).
 { eapply V.history;[exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)|exact Prefix]. }
 pose proof(proj1(proj2 Claimed))as Good.
 destruct(SourcePromiseCallerChecking.projected mode fuel pins ds hash parts base gate jobs owner key claimed computed Query Good Held)as[Caller Interleave].
 destruct(SourcePromiseClaimedInterleave.history mode fuel pins ds hash parts base gate jobs owner key _ _ Interleave Good Held)as[Records[Owned Same]].
 split;[exact Caller|split].
 - eapply V.history;[exact Caller|exact Claimed].
 - split;[exact Interleave|split;[exact Owned|]].
   unfold SourcePromiseAvailableFreshClaim.Fresh;rewrite Same;exact Fresh.
Qed.
Theorem caller_actual before claimed after packet continuation:
 V.Valid ds before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key claimed after packet continuation->
 C.Runs mode fuel pins ds hash parts base gate jobs claimed after.
Proof.
 intros Prefix Claim(computed & resolved & checked & result & good & Packet & Query & Phase & Resolver & Good & Tail).
 destruct(checking before claimed computed Prefix Claim Query)as(Caller & Computed & Interleave & Held & Fresh).
 eapply SourcePromiseClaimAcquired.append;[exact Caller|].
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseResolverControl.actual mode fuel pins ds hash parts base gate jobs owner key result computed resolved Resolver Held)|].
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs owner key result resolved checked Good)|].
 exact(SourcePromiseInstallerControlledTail.actual mode fuel pins ds hash parts base gate jobs owner key packet checked after continuation Tail).
Qed.
Theorem actual(T:Type)stride programs prefix origin claimed after packet continuation:
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)prefix origin->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(M.caller T origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(M.caller T claimed)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourceParallelRuntimeControlledInstall.Body T mode fuel pins ds hash parts base gate jobs owner key claimed after packet continuation->
 exists visits,R.Trace T mode fuel pins ds hash parts base gate jobs claimed visits after.
Proof.
 intros Prefix Claim[Executed Frame].
 pose proof(SourceParallelReadClaimReady.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix origin Prefix)as Initialized.
 pose proof(caller_actual(M.caller T origin)(M.caller T claimed)(M.caller T after)packet continuation Initialized Claim Executed)as Run.
 destruct(M.lift T mode fuel pins ds hash parts base gate jobs _ _ Run claimed eq_refl)as[visits Actual].
 exists visits;rewrite Frame;apply(R.included T mode fuel pins ds hash parts base gate jobs).
 exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Actual).
Qed.
End Program.
End SourceParallelReadInstallerHistory.
Print Assumptions SourceParallelReadInstallerHistory.actual.
