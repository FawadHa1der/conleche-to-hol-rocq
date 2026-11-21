(** Exact value branches of pinned balanceL/balanceLErase. None marks
    the source's proof-eliminated impossible branches; totality requires
    and will be derived from the actual balanced-tree preconditions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeBalanceLeft.
Import SourceTreeCore.
Definition InsertPre left right:=RootBalance left right \/ (1<=left /\ RootBalance(left-1)right).
Definition ErasePre left right:=(3*left<=9*right+3*right+right+3 /\ right+1<=left) \/
 RootBalance left(right+1) \/ RootBalance left right.
Definition run(erase:bool)k l r:option Tree:=match r with
 |Leaf=>match l with
   |Leaf=>Some(Inner 1 k Leaf Leaf)
   |Inner ls lk ll lr=>match ll,lr with
     |Leaf,Leaf=>Some(Inner 2 k l Leaf)
     |Leaf,Inner _ lrk _ _=>Some(Inner 3 lrk(Inner 1 lk Leaf Leaf)(Inner 1 k Leaf Leaf))
     |Inner _ _ _ _,Leaf=>Some(Inner 3 lk ll(Inner 1 k Leaf Leaf))
     |Inner _ _ _ _,Inner lrs _ _ _=>if erase then Some(Inner(1+ls)lk ll(Inner(1+lrs)k lr Leaf))else None
     end end
 |Inner rs _ _ _=>match l with
   |Leaf=>Some(Inner(1+rs)k Leaf r)
   |Inner ls lk ll lr=>if 3*rs<?ls then match ll,lr with
     |Inner lls _ _ _,Inner lrs lrk lrl lrr=>
       if lrs<?2*lls then Some(Inner(1+ls+rs)lk ll(Inner(1+rs+lrs)k lr r))
       else Some(Inner(1+ls+rs)lrk(Inner(1+lls+size lrl)lk ll lrl)(Inner(1+rs+size lrr)k lrr r))
     |_,_=>None end
     else Some(Inner(1+ls+rs)k l r)
   end end.
Theorem zero t:Balanced t->size t=0->t=Leaf.
Proof.
 intros Balanced Zero;destruct t as[|n k l r];[reflexivity|].
 inversion Balanced;subst;cbn[size]in Zero;lia.
Qed.
Theorem insert_pre_erase left right:InsertPre left right->ErasePre left right.
Proof. unfold InsertPre,ErasePre,RootBalance;lia. Qed.
End SourceTreeBalanceLeft.
Print Assumptions SourceTreeBalanceLeft.insert_pre_erase.
