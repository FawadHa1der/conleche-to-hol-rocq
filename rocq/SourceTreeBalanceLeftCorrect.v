(** All exact left-balancing branches are total under the library's own
    insertion/erasure preconditions, with no impossible-branch witness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTreeCore SourceTreeBalanceLeft
 SourceTreeBalanceLeftLeaf SourceTreeBalanceLeftNode.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeBalanceLeftCorrect.
Module L:=SourceTreeBalanceLeft.
Module F:=SourceTreeBalanceLeftLeaf.
Module N:=SourceTreeBalanceLeftNode.
Theorem complete erase k l r:Balanced l->Balanced r->F.Pre erase(size l)(size r)->exists out,
 L.run erase k l r=Some out /\ Balanced out /\ size out=1+size l+size r /\ keys out=keys l++k::keys r.
Proof.
 intros Left Right Pre;destruct r as[|rs rk rl rr].
 - destruct(F.complete erase k l Left Pre)as[out[Run[Balance[Size Keys]]]].
   exists out;rewrite Nat.add_0_r;split;[exact Run|split;[exact Balance|split;assumption]].
 - apply N.complete;[exact Left|exact Right|].
   destruct erase;[exact Pre|apply L.insert_pre_erase;exact Pre].
Qed.
End SourceTreeBalanceLeftCorrect.
Print Assumptions SourceTreeBalanceLeftCorrect.complete.
