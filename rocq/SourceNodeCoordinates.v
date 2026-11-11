(** Positive list positions use their actual entry for both stored data
    and universe instances. The source height rank makes every computed
    hole owner shallower than the node whose stack contains the hole. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockPositivity NestedPosDeriv StoredLfpDatum
  SourcePosTree SourceNodeList SourceNodeOwners.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeCoordinates.
Import BlockPositivity NestedPositivity.
Lemma entry_successor:forall ns i,SourceNodeOwners.entry ns(S i)=nth i ns SourcePosTree.defaultTree.
Proof. intros;unfold SourceNodeOwners.entry;replace(S i-1)with i by lia;reflexivity. Qed.
Lemma datum:forall V(own:StoredLfpDatum.Data V)blocks env ns b,0<b->
  SourceNodeList.datum own blocks env ns b=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key(SourceNodeOwners.entry ns b))).
Proof. intros V own blocks env ns[|i]positive;[lia|cbn[SourceNodeList.datum];rewrite entry_successor;reflexivity]. Qed.
Lemma levels:forall env ns phi b,0<b->SourceNodeList.levels env ns phi b=
  UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key(SourceNodeOwners.entry ns b))))
    (keyLevels(SourcePosTree.key(SourceNodeOwners.entry ns b))).
Proof. intros env ns phi[|i]positive;[lia|cbn[SourceNodeList.levels];rewrite entry_successor;reflexivity]. Qed.
Theorem owner_depth:forall ops env ctx ns par,
  Forall(SourceNodeRuns.SourceNodeRuns.Runs ops env ctx)ns->SourceNodeOwners.ParentPtrs ns par->
  forall b,0<b->b<=length ns->forall i h,nth_error(rev(SourcePosTree.ancestor(SourceNodeOwners.entry ns b)))i=Some h->
  SourcePosTree.depth ns(SourceNodeOwners.owner ns par b i)<SourcePosTree.depth ns b.
Proof.
  intros ops env ctx ns par runs parents b positive bound i h found.
  destruct(SourceNodeOwners.found ops env ctx ns par runs parents(S b)b ltac:(lia)positive bound i h found)
    as[opos[obound[_[height rest]]]].
  fold(SourceNodeOwners.owner ns par b i)in opos,obound,height.
  pose proof(SourcePosTree.height_bound ns(SourceNodeOwners.entry ns(SourceNodeOwners.owner ns par b i))
    (SourceNodeOwners.entry_in ns _ opos obound))as maximum.
  destruct b as[|b];[lia|];destruct(SourceNodeOwners.owner ns par(S b)i)as[|o]eqn:own;[lia|].
  cbn[SourcePosTree.depth];rewrite !entry_successor in height,maximum.
  rewrite(entry_successor ns o)in height.
  lia.
Qed.
End SourceNodeCoordinates.
Print Assumptions SourceNodeCoordinates.owner_depth.
