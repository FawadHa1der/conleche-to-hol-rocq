(** The exact small-tree branches of balanceL and balanceLErase. Their
    source preconditions force every omitted grandchild to be empty. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeBalanceLeft.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeBalanceLeftLeaf.
Module L:=SourceTreeBalanceLeft.
Definition Pre(erase:bool)left right:=if erase then L.ErasePre left right else L.InsertPre left right.
Ltac expose_balance:=
 repeat match goal with H:Balanced(Inner _ _ _ _)|-_=>inversion H;clear H;subst end;
 cbn[size]in *;unfold L.ErasePre,L.InsertPre,RootBalance in *.
Ltac empty_children:=
 repeat match goal with H:Balanced ?t|-_=>is_var t;
   let Zero:=fresh "Zero" in assert(Zero:size t=0)by lia;
   let Empty:=fresh "Empty" in pose proof(L.zero t H Zero)as Empty;subst t end;
 cbn[size]in *.
Ltac build_balance:=first[assumption|apply balanced_leaf|
 eapply balanced_inner;[build_balance|build_balance|unfold RootBalance;cbn[size];lia|cbn[size];lia]].
Ltac finish_leaf:=eexists;split;[reflexivity|split;[build_balance|split;
 [cbn[size];lia|cbn[keys];repeat rewrite app_assoc;reflexivity]]].
Theorem complete erase k l:Balanced l->Pre erase(size l)0->exists out,
 L.run erase k l Leaf=Some out /\ Balanced out /\ size out=1+size l /\ keys out=keys l++[k].
Proof.
 intros Balance Allowed;destruct l as[|ls lk ll lr].
 - destruct erase;unfold Pre in Allowed;expose_balance;finish_leaf.
 - destruct ll as[|lls llk lll llr];destruct lr as[|lrs lrk lrl lrr];destruct erase;
   unfold Pre in Allowed;expose_balance;empty_children;try solve[exfalso;lia].
   all:finish_leaf.
Qed.
End SourceTreeBalanceLeftLeaf.
Print Assumptions SourceTreeBalanceLeftLeaf.complete.
