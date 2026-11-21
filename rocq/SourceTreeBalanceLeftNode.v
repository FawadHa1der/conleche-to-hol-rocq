(** The pinned nonempty-right balancing branches: no rotation, single
    rotation, and double rotation preserve exact keys and cached sizes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeBalanceLeft SourceTreeBalanceLeftLeaf.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeBalanceLeftNode.
Module L:=SourceTreeBalanceLeft.
Import SourceTreeBalanceLeftLeaf.
Ltac finish_node:=eexists;split;[reflexivity|split;[build_balance|split;
 [cbn[size];lia|cbn[keys];repeat first[rewrite<-app_assoc|progress cbn[app]];reflexivity]]].
Theorem complete erase k l rs rk rl rr:
 Balanced l->Balanced(Inner rs rk rl rr)->L.ErasePre(size l)rs->exists out,
 L.run erase k l(Inner rs rk rl rr)=Some out /\ Balanced out /\
 size out=1+size l+rs /\ keys out=keys l++k::keys(Inner rs rk rl rr).
Proof.
 intros Left Right Allowed;destruct l as[|ls lk ll lr].
 - cbn[L.run];expose_balance;empty_children;finish_node.
 - destruct(3*rs<?ls)eqn:Heavy.
   + pose proof Heavy as Large;apply Nat.ltb_lt in Large.
     cbn[L.run];rewrite Heavy;destruct ll as[|lls llk lll llr];destruct lr as[|lrs lrk lrl lrr];
     try solve[expose_balance;exfalso;lia].
     destruct(lrs<?2*lls)eqn:Single.
     * pose proof Single as Ratio;apply Nat.ltb_lt in Ratio;expose_balance;empty_children;finish_node.
     * pose proof Single as Ratio;apply Nat.ltb_ge in Ratio;expose_balance;empty_children;finish_node.
   + pose proof Heavy as Small;apply Nat.ltb_ge in Small.
     cbn[L.run];rewrite Heavy;expose_balance;empty_children;finish_node.
Qed.
End SourceTreeBalanceLeftNode.
Print Assumptions SourceTreeBalanceLeftNode.complete.
