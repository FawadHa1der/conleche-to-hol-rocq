(** A successful reply either originates at a fresh claim release or
    retains that original promise through actual foreign scheduler steps.
    Only the maintained claim/record invariants are required at entry. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourceParallelInstallBody SourcePromiseForeignScheduler SourcePromiseClaimedScheduler SourcePromiseClaimAcquired
 SourcePromiseForeignClaimReply SourcePromiseProtocol SourceDeferredPromiseLookup
 SourceTypedRefProtocol SourceInstallPublicationControl SourcePromiseClaimReadyInvariant
 SourceInstallClaimFresh SourceInstallPublicationArrayValid.
Unset Implicit Arguments.
Module SourcePromiseAvailableFreshClaim.
Definition Fresh key s:=nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body s))key=
 Some(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot).
Definition ReplyFresh owner key s:=forall cell,nth_error(SourcePromiseFineSchedulerExecution.records s)key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner=SourceTypedRefProtocol.Returned(inr true)->Fresh key s.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem preserved before after key:
 SourcePromiseClaimReadyInvariant.Valid ds before->
 SourcePromiseForeignScheduler.Step mode fuel pins ds hash parts base gate jobs owner(SourcePromiseCallerScheduler.shared before)after->
 ReplyFresh owner key(SourcePromiseCallerScheduler.shared before)->ReplyFresh owner key after.
Proof.
 intros Prefix Foreign Prior cell At Reply.
 destruct(SourcePromiseForeignClaimReply.origin mode fuel pins ds hash parts base gate jobs owner
  (SourcePromiseCallerScheduler.shared before)after key cell Foreign At Reply)as[[old[Before Returned]]|[old[next[value[replacement[Before[Claim Same]]]]]]].
 - assert(Valid:SourcePromiseForeignScheduler.Valid(SourcePromiseCallerScheduler.shared before)).
   { exact(proj1(proj2 Prefix)). }
   pose proof(SourcePromiseClaimReadyInvariant.held ds before key old owner(proj2(proj2 Prefix))Before Returned)as Held.
   destruct(SourcePromiseForeignScheduler.retained mode fuel pins ds hash parts base gate jobs owner key _ _ Foreign Valid Held)as[Good[Owned Equal]].
   unfold Fresh;rewrite Equal;exact(Prior old Before Returned).
 - unfold Fresh;rewrite Same.
   apply(proj1 Prefix key old Before).
   eapply SourceInstallClaimFresh.origin;[|exact Claim].
   eapply SourceInstallPublicationArrayValid.lookup;[exact(proj1(proj2 Prefix))|exact Before].
Qed.
End Program.
End SourcePromiseAvailableFreshClaim.
