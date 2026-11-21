(** Exact source glue selects its extreme from the larger cached subtree,
    then applies the erasure balancing operation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeViews SourceTreeBalanceLeft
 SourceTreeBalanceLeftCorrect SourceTreeBalanceRight.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeGlue.
Module V:=SourceTreeViews.
Module L:=SourceTreeBalanceLeft.
Module LC:=SourceTreeBalanceLeftCorrect.
Module R:=SourceTreeBalanceRight.
Definition run l r:option Tree:=match l,r with
 |Leaf,_=>Some r|_,Leaf=>Some l
 |Inner ls _ _ _,Inner rs _ _ _=>if ls<?rs then
   match V.minView r with None=>None|Some(d,next)=>L.run true d l next end
   else match V.maxView l with None=>None|Some(d,next)=>R.run true d next r end end.
Theorem complete l r:Balanced l->Balanced r->RootBalance(size l)(size r)->exists out,
 run l r=Some out /\ Balanced out /\ size out=size l+size r /\ keys out=keys l++keys r.
Proof.
 intros Left Right Root;destruct l as[|ln lk ll lr];[exists r;split;[reflexivity|split;[exact Right|split;reflexivity]]|].
 destruct r as[|rn rk rl rr].
 - exists(Inner ln lk ll lr);split;[reflexivity|split;[exact Left|split;[cbn[size];lia|rewrite app_nil_r;reflexivity]]].
 - unfold run;destruct(ln<?rn)eqn:Compare.
   + destruct(V.min_complete(Inner rn rk rl rr)Right ltac:(discriminate))as[d[next[Call[Good[Metadata Keys]]]]];rewrite Call.
     assert(Pre:L.ErasePre ln(size next))by(apply(V.erase_pre ln rn(size next));cbn[size]in *;unfold RootBalance in *;lia).
     destruct(LC.complete true d(Inner ln lk ll lr)next Left Good Pre)as[out[Step[Valid[OutSize OutKeys]]]].
     exists out;split;[exact Step|split;[exact Valid|split;[cbn[size]in *;lia|rewrite Keys;exact OutKeys]]].
   + destruct(V.max_complete(Inner ln lk ll lr)Left ltac:(discriminate))as[d[next[Call[Good[Metadata Keys]]]]];rewrite Call.
     assert(Pre:L.ErasePre rn(size next))by(apply(V.erase_pre rn ln(size next));cbn[size]in *;unfold RootBalance in *;lia).
     destruct(R.complete true d next(Inner rn rk rl rr)Good Right Pre)as[out[Step[Valid[OutSize OutKeys]]]].
     exists out;split;[exact Step|split;[exact Valid|split;[cbn[size]in *;lia|]]].
     rewrite Keys,OutKeys,<-app_assoc;reflexivity.
Qed.
End SourceTreeGlue.
Print Assumptions SourceTreeGlue.complete.
