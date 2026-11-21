(** Pinned minView/maxView recurse down the actual extreme branch and
    rebalance the remaining tree with balanceRErase/balanceLErase. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeBalanceLeft
 SourceTreeBalanceLeftCorrect SourceTreeBalanceRight.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeViews.
Module L:=SourceTreeBalanceLeft.
Module LC:=SourceTreeBalanceLeftCorrect.
Module R:=SourceTreeBalanceRight.
Fixpoint minView t:option(nat*Tree):=match t with
 |Leaf=>None
 |Inner _ k l r=>match l with
   |Leaf=>Some(k,r)
   |Inner _ _ _ _=>match minView l with
     |None=>None|Some(d,next)=>match R.run true k next r with
       |None=>None|Some out=>Some(d,out)end end end end.
Fixpoint maxView t:option(nat*Tree):=match t with
 |Leaf=>None
 |Inner _ k l r=>match r with
   |Leaf=>Some(k,l)
   |Inner _ _ _ _=>match maxView r with
     |None=>None|Some(d,next)=>match L.run true k l next with
       |None=>None|Some out=>Some(d,out)end end end end.
Lemma erase_pre other old next:RootBalance other old->next<=old->old<=S next->L.ErasePre other next.
Proof.
 intros Root Low High;unfold L.ErasePre;destruct(Nat.eq_dec old next)as[->|Different];[tauto|].
 assert(Equal:old=next+1)by lia;rewrite Equal in Root;tauto.
Qed.
Theorem min_complete t:Balanced t->t<>Leaf->exists d out,
 minView t=Some(d,out) /\ Balanced out /\ S(size out)=size t /\ keys t=d::keys out.
Proof.
 intro Balance;induction Balance as[|n k l r Left IHLeft Right IHRight Root Size];intro Nonempty;[contradiction|].
 destruct l as[|ln lk ll lr].
 - exists k,r;split;[reflexivity|split;[exact Right|split;[cbn[size]in *;lia|reflexivity]]].
 - destruct(IHLeft ltac:(discriminate))as[d[next[Call[Good[Metadata Keys]]]]].
   assert(Pre:L.ErasePre(size r)(size next))by(apply(erase_pre(size r)ln(size next));cbn[size]in *;unfold RootBalance in *;lia).
   destruct(R.complete true k next r Good Right Pre)as[out[Step[Valid[OutSize OutKeys]]]].
   exists d,out;split.
   + change(match minView(Inner ln lk ll lr)with None=>None|Some(d',next')=>match R.run true k next' r with None=>None|Some out'=>Some(d',out')end end=Some(d,out)).
     rewrite Call,Step;reflexivity.
   + split;[exact Valid|split;[cbn[size]in *;lia|]].
     change(keys(Inner ln lk ll lr)++k::keys r=d::keys out);rewrite Keys,OutKeys;reflexivity.
Qed.
Theorem max_complete t:Balanced t->t<>Leaf->exists d out,
 maxView t=Some(d,out) /\ Balanced out /\ S(size out)=size t /\ keys t=keys out++[d].
Proof.
 intro Balance;induction Balance as[|n k l r Left IHLeft Right IHRight Root Size];intro Nonempty;[contradiction|].
 destruct r as[|rn rk rl rr].
 - exists k,l;split;[reflexivity|split;[exact Left|split;[cbn[size]in *;lia|reflexivity]]].
 - destruct(IHRight ltac:(discriminate))as[d[next[Call[Good[Metadata Keys]]]]].
   assert(Pre:L.ErasePre(size l)(size next))by(apply(erase_pre(size l)rn(size next));cbn[size]in *;unfold RootBalance in *;lia).
   destruct(LC.complete true k l next Left Good Pre)as[out[Step[Valid[OutSize OutKeys]]]].
   exists d,out;split.
   + change(match maxView(Inner rn rk rl rr)with None=>None|Some(d',next')=>match L.run true k l next' with None=>None|Some out'=>Some(d',out')end end=Some(d,out)).
     rewrite Call,Step;reflexivity.
   + split;[exact Valid|split;[cbn[size]in *;lia|]].
     change(keys l++k::keys(Inner rn rk rl rr)=keys out++[d]);rewrite Keys,OutKeys.
     rewrite<-app_assoc;reflexivity.
Qed.
End SourceTreeViews.
Print Assumptions SourceTreeViews.min_complete.
Print Assumptions SourceTreeViews.max_complete.
