(** Exact owner computation when the walk enters a later child node. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax NestedPosDeriv SourcePosTree SourceNodeOwners.
Unset Implicit Arguments.
Module SourceNodeChildOwner.
Theorem owner:forall ns par b child,par child=b->b<child->forall i,
  SourceNodeOwners.owner ns par child i=
  if i<?length(SourcePosTree.ancestor(SourceNodeOwners.entry ns b))then SourceNodeOwners.owner ns par b i else b.
Proof.
  intros ns par b child parent earlier i;unfold SourceNodeOwners.owner at 1;cbn[SourceNodeOwners.ownerFuel];rewrite parent.
  assert(before:(b<?child)=true)by(apply Nat.ltb_lt;exact earlier);rewrite before,andb_true_r.
  destruct(i<?length(SourcePosTree.ancestor(SourceNodeOwners.entry ns b)));[|reflexivity].
  apply SourceNodeOwners.fuel;lia.
Qed.
End SourceNodeChildOwner.
Print Assumptions SourceNodeChildOwner.owner.
