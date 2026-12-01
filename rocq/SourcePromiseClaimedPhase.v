(** Source installers start and resolve only after winning their record
    claim. Under that guard, interleaved resolver instructions cannot
    change an unclaimed record's initial promise. Cleanup is deliberately
    outside this pre-abandonment transition system. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseFinePhase SourcePromiseClaimInvariant
 SourcePromiseProtocol SourceDeferredPromiseLookup SourceInstallPublicationControl ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseClaimedPhase.
Module W:=SourcePromiseFinePhase.
Module R:=SourceInstallPublicationControl.
Module P:=SourcePromiseProtocol.
Definition Owns(records:list(R.State W.Packet))owner key:=exists cell,
 nth_error records key=Some cell /\ R.ticket W.Packet cell=R.Held owner.
Definition Allowed records owner before after:=match before with
 |W.Idle=>match after with W.Checking key _=>Owns records owner key|_=>False end
 |W.Resolve key _|W.Active key _=>Owns records owner key
 |_=>True end.
Theorem changed states records owner key cell:
 SourcePromiseClaimInvariant.Holds SourceDeferredPromiseLookup.Slot W.Packet states records->
 Owns records owner key->
 SourcePromiseClaimInvariant.Holds SourceDeferredPromiseLookup.Slot W.Packet
  (ExportRoundsSet.set(P.State SourceDeferredPromiseLookup.Slot)states key cell)records.
Proof.
 intros Before[owned[At Held]]index record Found Unclaimed.
 destruct(Nat.eq_dec index key)as[Same|Different].
 - subst index;rewrite At in Found;injection Found as Equal;subst record;rewrite Held in Unclaimed;discriminate.
 - rewrite ExportRoundsSet.lookup;apply Nat.eqb_neq in Different;rewrite Different.
   exact(Before index record Found Unclaimed).
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition Step records owner states before out after:=
 W.Step mode fuel pins ds hash parts owner states before out after /\ Allowed records owner before after.
Theorem preserved records owner states before out after:
 Step records owner states before out after->
 SourcePromiseClaimInvariant.Holds SourceDeferredPromiseLookup.Slot W.Packet states records->
 SourcePromiseClaimInvariant.Holds SourceDeferredPromiseLookup.Slot W.Packet out records.
Proof.
 intros[Actual Guard]Before;destruct Actual;cbn[Allowed]in Guard;try exact Before.
 - eapply changed;[exact Before|exact Guard].
 - eapply changed;[exact Before|exact Guard].
Qed.
End Program.
End SourcePromiseClaimedPhase.
