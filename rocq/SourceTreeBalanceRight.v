(** Exact pinned balanceR/balanceRErase branches. Reflection connects them
    to the proved left implementation, including cached-size arithmetic. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeMirror SourceTreeBalanceLeft
 SourceTreeBalanceLeftLeaf SourceTreeBalanceLeftCorrect.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeBalanceRight.
Module M:=SourceTreeMirror.
Module L:=SourceTreeBalanceLeft.
Module F:=SourceTreeBalanceLeftLeaf.
Module C:=SourceTreeBalanceLeftCorrect.
Definition run(erase:bool)k l r:option Tree:=match l with
 |Leaf=>match r with
   |Leaf=>Some(Inner 1 k Leaf Leaf)
   |Inner rs rk rl rr=>match rl,rr with
     |Leaf,Leaf=>Some(Inner 2 k Leaf r)
     |Leaf,Inner _ _ _ _=>Some(Inner 3 rk(Inner 1 k Leaf Leaf)rr)
     |Inner _ rlk _ _,Leaf=>Some(Inner 3 rlk(Inner 1 k Leaf Leaf)(Inner 1 rk Leaf Leaf))
     |Inner rls _ _ _,Inner _ _ _ _=>if erase then Some(Inner(1+rs)rk(Inner(1+rls)k Leaf rl)rr)else None
     end end
 |Inner ls _ _ _=>match r with
   |Leaf=>Some(Inner(1+ls)k l Leaf)
   |Inner rs rk rl rr=>if 3*ls<?rs then match rl,rr with
     |Inner rls rlk rll rlr,Inner rrs _ _ _=>
       if rls<?2*rrs then Some(Inner(1+ls+rs)rk(Inner(1+ls+rls)k l rl)rr)
       else Some(Inner(1+ls+rs)rlk(Inner(1+ls+size rll)k l rll)(Inner(1+rrs+size rlr)rk rlr rr))
     |_,_=>None end
     else Some(Inner(1+ls+rs)k l r)
   end end.
Ltac reflect_case:=
 cbn[run L.run M.mirror];
 repeat rewrite M.size_same;repeat rewrite M.twice;
 repeat match goal with |-context[if ?b then _ else _]=>destruct b end;
 cbn[option_map M.mirror];repeat rewrite M.size_same;repeat rewrite M.twice;
 repeat first[reflexivity|solve[lia]|progress f_equal].
Theorem reflection erase k l r:run erase k l r=option_map M.mirror(L.run erase k(M.mirror r)(M.mirror l)).
Proof.
 destruct l as[|ls lk ll lr];destruct r as[|rs rk rl rr].
 - reflexivity.
 - destruct rl as[|rls rlk rll rlr];destruct rr as[|rrs rrk rrl rrr];reflect_case.
 - reflect_case.
 - destruct rl as[|rls rlk rll rlr];destruct rr as[|rrs rrk rrl rrr];reflect_case.
Qed.
Theorem complete erase k l r:Balanced l->Balanced r->F.Pre erase(size r)(size l)->exists out,
 run erase k l r=Some out /\ Balanced out /\ size out=1+size l+size r /\ keys out=keys l++k::keys r.
Proof.
 intros Left Right Pre.
 assert(Reflected:F.Pre erase(size(M.mirror r))(size(M.mirror l)))by(rewrite !M.size_same;exact Pre).
 destruct(C.complete erase k(M.mirror r)(M.mirror l)(M.balanced r Right)(M.balanced l Left)Reflected)
 as[out[Run[Balance[Size Keys]]]].
 exists(M.mirror out);split;[rewrite reflection,Run;reflexivity|split;[apply M.balanced;exact Balance|split]].
 - rewrite !M.size_same in *;lia.
 - rewrite M.keys_reversed,Keys,!M.keys_reversed,rev_app_distr;cbn[rev];rewrite !rev_involutive,<-app_assoc;reflexivity.
Qed.
End SourceTreeBalanceRight.
Print Assumptions SourceTreeBalanceRight.reflection.
Print Assumptions SourceTreeBalanceRight.complete.
