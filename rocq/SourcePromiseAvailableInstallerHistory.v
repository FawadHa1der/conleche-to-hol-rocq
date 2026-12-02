(** Actual completed caller installation from the maintained claim invariant.
    This extracts the caller-only proofs without importing the older runtime
    completion wrappers; no statement or proof assumption is weakened. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall
 SourcePromiseClaimReadyInvariant SourcePromiseAvailableTakeFresh SourcePromiseAvailableFreshClaim
 SourcePromiseCallerChecking SourcePromiseClaimedInterleave SourcePromiseForeignScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseClaimedPhase SourcePromiseClaimAcquired
 SourcePromiseInstallerControlled SourcePromiseResolverControl SourcePromiseCallerGoodB
 SourcePromiseInstallerControlledTail.
Unset Implicit Arguments.
Module SourcePromiseAvailableInstallerHistory.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner key:nat).
Theorem checking before claimed computed:
 SourcePromiseClaimReadyInvariant.Valid ds before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseCallerChecking.Runs mode fuel pins ds hash parts base gate jobs owner key claimed computed->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs claimed computed /\ SourcePromiseClaimReadyInvariant.Valid ds computed /\
 SourcePromiseClaimedInterleave.Runs mode fuel pins ds hash parts base gate jobs owner(SourcePromiseCallerScheduler.shared claimed)(SourcePromiseCallerScheduler.shared computed) /\
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared computed))owner key /\
 SourcePromiseAvailableFreshClaim.Fresh key(SourcePromiseCallerScheduler.shared computed).
Proof.
 intros Prefix Call Query.
 destruct(SourcePromiseAvailableTakeFresh.actual mode fuel pins ds hash parts base gate jobs owner key before claimed Prefix Call)as[Held Fresh].
 assert(Claimed:SourcePromiseClaimReadyInvariant.Valid ds claimed).
 { eapply SourcePromiseClaimReadyInvariant.history;[exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)|exact Prefix]. }
 pose proof(proj1(proj2 Claimed))as Good.
 destruct(SourcePromiseCallerChecking.projected mode fuel pins ds hash parts base gate jobs owner key claimed computed Query Good Held)as[Caller Interleave].
 destruct(SourcePromiseClaimedInterleave.history mode fuel pins ds hash parts base gate jobs owner key _ _ Interleave Good Held)as[Records[Owned Same]].
 split;[exact Caller|split].
 - eapply SourcePromiseClaimReadyInvariant.history;[exact Caller|exact Claimed].
 - split;[exact Interleave|split;[exact Owned|]].
   unfold SourcePromiseAvailableFreshClaim.Fresh;rewrite Same;exact Fresh.
Qed.
Theorem caller_actual before claimed after packet continuation:
 SourcePromiseClaimReadyInvariant.Valid ds before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key claimed after packet continuation->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs claimed after.
Proof.
 intros Prefix Claim(computed & resolved & checked & result & good & Packet & Query & Phase & Resolver & Good & Tail).
 destruct(checking before claimed computed Prefix Claim Query)as(Caller & Computed & Interleave & Held & Fresh).
 eapply SourcePromiseClaimAcquired.append;[exact Caller|].
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseResolverControl.actual mode fuel pins ds hash parts base gate jobs owner key result computed resolved Resolver Held)|].
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs owner key result resolved checked Good)|].
 exact(SourcePromiseInstallerControlledTail.actual mode fuel pins ds hash parts base gate jobs owner key packet checked after continuation Tail).
Qed.
End Program.
End SourcePromiseAvailableInstallerHistory.
Print Assumptions SourcePromiseAvailableInstallerHistory.caller_actual.
