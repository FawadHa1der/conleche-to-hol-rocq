(** Other claimed installers cannot touch the promise belonging to a
    held claim. This is a frame over actual per-instruction resolver
    effects, not a quiescence or completed-publication assumption. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseClaimedPhase SourcePromiseFinePhase SourceInstallPublicationControl
 SourcePromiseProtocol SourceDeferredPromiseLookup ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseClaimedFrame.
Module C:=SourcePromiseClaimedPhase.
Module W:=SourcePromiseFinePhase.
Lemma distinct records observer actor key index:
 observer<>actor->C.Owns records observer key->C.Owns records actor index->key<>index.
Proof.
 intros Different[cell[At Held]][other[There Owned]]Equal;subst index.
 rewrite At in There;injection There as Equal;subst other;rewrite Held in Owned.
 injection Owned as Equal;apply Different;exact Equal.
Qed.
Lemma outside states key index cell:key<>index->
 nth_error(ExportRoundsSet.set(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)states index cell)key=nth_error states key.
Proof. intro Different;rewrite ExportRoundsSet.lookup;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem preserved records observer actor key states before out after:
 observer<>actor->C.Owns records observer key->
 C.Step mode fuel pins ds hash parts records actor states before out after->
 nth_error out key=nth_error states key.
Proof.
 intros Different Held[Actual Guard];destruct Actual;try reflexivity;apply outside.
 - eapply distinct;[exact Different|exact Held|exact Guard].
 - eapply distinct;[exact Different|exact Held|exact Guard].
Qed.
End Program.
End SourcePromiseClaimedFrame.
