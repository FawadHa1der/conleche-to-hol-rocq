(** A good typed reference has one logical value, whether stored in the
    occupied cell or held by its unique current reader/modifier. *)
From ConLeche Require Import SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceTypedRefValueUnique.
Theorem unique(V R:Type)(s:SourceTypedRefProtocol.State V R)value other:
 SourceTypedRefProtocol.Good value s->SourceTypedRefProtocol.Good other s->value=other.
Proof.
 intros Good Other;unfold SourceTypedRefProtocol.Good in Other.
 destruct(SourceTypedRefProtocol.cell s)as[stored|]eqn:Cell.
 - unfold SourceTypedRefProtocol.Good in Good;rewrite Cell in Good;destruct Good as[Value Empty];destruct Other as[Equal Rest];congruence.
 - destruct Other as[owner[Own Rest]];symmetry;exact(proj1(proj2(SourceTypedRefProtocol.owner V R value s owner other Good Own))).
Qed.
End SourceTypedRefValueUnique.
Print Assumptions SourceTypedRefValueUnique.unique.
