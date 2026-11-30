(** An actual slot publication changes only the indexed promise.
    This holds for repeated resolution as well as the unresolved case. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseSlots SourcePromiseAtomic ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromisePublicationFrame.
Section Payload.
Context(A:Type).
Theorem others who key value states next:SourcePromiseSlots.publish A who key value states=Some next->
 forall other,other<>key->nth_error next other=nth_error states other.
Proof.
 unfold SourcePromiseSlots.publish;destruct(nth_error states key)as[state|].
 - destruct(SourcePromiseAtomic.run A who(Some value)state)as[out|];[|discriminate].
   intro Run;injection Run as Equal;subst next;intros other Different.
   rewrite ExportRoundsSet.lookup;apply Nat.eqb_neq in Different;rewrite Different;reflexivity.
 - intro Run;injection Run as Equal;subst next;intros;reflexivity.
Qed.
End Payload.
End SourcePromisePublicationFrame.
Print Assumptions SourcePromisePublicationFrame.others.
