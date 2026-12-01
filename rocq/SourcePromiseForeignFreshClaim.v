(** A successful reply either originates at a fresh claim release or
    retains that original promise through actual foreign scheduler steps. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourceParallelInstallBody SourcePromiseForeignScheduler SourcePromiseClaimedScheduler SourcePromiseClaimAcquired
 SourcePromiseForeignClaimReply SourcePromiseProtocol SourceDeferredPromiseLookup
 SourceTypedRefProtocol SourceInstallPublicationControl.
Unset Implicit Arguments.
Module SourcePromiseForeignFreshClaim.
Definition Fresh key s:=nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body s))key=
 Some(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot).
Definition ReplyFresh owner key s:=forall cell,nth_error(SourcePromiseFineSchedulerExecution.records s)key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner=SourceTypedRefProtocol.Returned(inr true)->Fresh key s.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem preserved before after key:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseForeignScheduler.Step mode fuel pins ds hash parts base gate jobs owner(SourcePromiseCallerScheduler.shared before)after->
 ReplyFresh owner key(SourcePromiseCallerScheduler.shared before)->ReplyFresh owner key after.
Proof.
 intros Prefix Foreign Prior cell At Reply.
 destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Prefix)as[visits History].
 destruct(SourcePromiseForeignClaimReply.origin mode fuel pins ds hash parts base gate jobs owner
  (SourcePromiseCallerScheduler.shared before)after key cell Foreign At Reply)as[[old[Before Returned]]|[old[next[value[replacement[Before[Claim Same]]]]]]].
 - assert(Valid:SourcePromiseForeignScheduler.Valid(SourcePromiseCallerScheduler.shared before)).
   { eapply SourcePromiseClaimedScheduler.valid_history;[exact History|apply SourcePromiseClaimedScheduler.initial_records]. }
   pose proof(SourcePromiseClaimAcquired.held mode fuel pins ds hash parts base gate jobs before key old owner Prefix Before Returned)as Held.
   destruct(SourcePromiseForeignScheduler.retained mode fuel pins ds hash parts base gate jobs owner key _ _ Foreign Valid Held)as[Good[Owned Equal]].
   unfold Fresh;rewrite Equal;exact(Prior old Before Returned).
 - unfold Fresh;rewrite Same.
   exact(SourcePromiseClaimedScheduler.fresh_claim mode fuel pins ds hash parts base gate jobs visits _ key old owner value replacement next History Before Claim).
Qed.
End Program.
End SourcePromiseForeignFreshClaim.
