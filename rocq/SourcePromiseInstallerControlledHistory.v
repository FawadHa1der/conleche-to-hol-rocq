(** Project literal installer controls into the initialized caller history.
    Packet meaning is derived from the real publication call and persists
    along later execution; no returned-packet certificate is a premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseInstallerControlled
 SourcePromiseInstallerControlledTail SourcePromiseResolverControl SourcePromiseCallerChecking
 SourcePromiseCallerGoodB SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseClaimAcquired
 SourcePromiseTakeFreshReturned SourcePromiseClaimedScheduler SourcePromiseForeignScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseClaimedPhase SourceParallelInstallBody
 SourcePromiseFineHistory SourceDiagnosticInstallPacket.
Unset Implicit Arguments.
Module SourcePromiseInstallerControlledHistory.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner key:nat).
Theorem checking_actual before claimed computed:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before ->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))) ->
 SourcePromiseCallerChecking.Runs mode fuel pins ds hash parts base gate jobs owner key claimed computed ->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs claimed computed.
Proof.
 intros Prefix Claim Query.
 assert(Claimed:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)claimed).
 { eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Claim)]. }
 destruct(SourcePromiseTakeFreshReturned.actual mode fuel pins ds hash parts base gate jobs owner key before claimed Prefix Claim)as[Held Fresh].
 destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Claimed)as[visits History].
 assert(Records:SourcePromiseForeignScheduler.Valid(SourcePromiseCallerScheduler.shared claimed)).
 { eapply SourcePromiseClaimedScheduler.valid_history;[exact History|apply SourcePromiseClaimedScheduler.initial_records]. }
 exact(proj1(SourcePromiseCallerChecking.projected mode fuel pins ds hash parts base gate jobs owner key claimed computed Query Records Held)).
Qed.
Theorem actual before claimed after packet continuation:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before ->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))) ->
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key claimed after packet continuation ->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs claimed after.
Proof.
 intros Prefix Claim(computed & resolved & checked & result & good & Packet & Query & Phase & Resolver & Good & Tail).
 destruct(SourcePromiseCallerChecking.executed mode fuel pins ds hash parts base gate jobs owner key before claimed computed Prefix Claim Query)
 as(Computed & Interleave & Held & Fresh).
 eapply SourcePromiseClaimAcquired.append;[exact(checking_actual before claimed computed Prefix Claim Query)|].
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseResolverControl.actual mode fuel pins ds hash parts base gate jobs owner key result computed resolved Resolver Held)|].
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs owner key result resolved checked Good)|].
 exact(SourcePromiseInstallerControlledTail.actual mode fuel pins ds hash parts base gate jobs owner key packet checked after continuation Tail).
Qed.
Theorem packet_exact before claimed after packet continuation final:
 0<parts -> key<length ds ->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before ->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))) ->
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key claimed after packet continuation ->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs after final ->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts
  (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared final)))key.
Proof.
 intros Parts Bound Prefix Claim(computed & resolved & checked & result & good & Packet & Query & Phase & Resolver & Good & Tail)Later.
 destruct(SourcePromiseCallerChecking.executed mode fuel pins ds hash parts base gate jobs owner key before claimed computed Prefix Claim Query)
 as(Computed & Interleave & Held & Fresh).
 assert(Checked:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)checked).
 { eapply SourcePromiseClaimAcquired.append;[exact Computed|].
   eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseResolverControl.actual mode fuel pins ds hash parts base gate jobs owner key result computed resolved Resolver Held)|].
   exact(SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs owner key result resolved checked Good). }
 exact(SourcePromiseInstallerControlledTail.packet_exact mode fuel pins ds hash parts base gate jobs owner key packet checked after continuation final Parts Checked Bound Tail Later).
Qed.
End Program.
End SourcePromiseInstallerControlledHistory.
Print Assumptions SourcePromiseInstallerControlledHistory.actual.
Print Assumptions SourcePromiseInstallerControlledHistory.packet_exact.
