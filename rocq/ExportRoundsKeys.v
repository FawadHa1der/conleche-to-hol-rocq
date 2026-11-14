(** Exact dense/sparse chunk keys and measured lower-bound binary search. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsKeys.
Record Keys:=mkKeys{first:nat;count:nat;ids:list nat}.
Definition keyOf keys k:=match ids keys with[]=>first keys+k|_=>nth k(ids keys)0 end.
Fixpoint findFuel fuel(ids:list nat)j lo hi:=match fuel with
 |0=>lo|S fuel=>if lo<?hi then let mid:=(lo+hi)/2 in
   if nth mid ids 0<?j then findFuel fuel ids j(S mid)hi else findFuel fuel ids j lo mid
   else lo end.
Definition keysFind ids j lo hi:=findFuel(hi-lo)ids j lo hi.
Definition idx keys j:=match ids keys with
 |[]=>if(first keys<=?j)&&(j<?first keys+count keys)then Some(j-first keys)else None
 |_=>let k:=keysFind(ids keys)j 0(length(ids keys))in
   if(k<?count keys)&&(nth k(ids keys)0=?j)then Some k else None end.
Definition default:=mkKeys 0 0[].
Lemma midpoint lo hi:lo<hi->lo<=(lo+hi)/2<hi.
Proof.
 intro Range;pose proof(Nat.div_mod(lo+hi)2 ltac:(lia))as Div;
 pose proof(Nat.mod_upper_bound(lo+hi)2 ltac:(lia))as Rem;nia.
Qed.
Theorem fuel_irrelevant fuel1:forall fuel2 ids j lo hi,hi-lo<=fuel1->hi-lo<=fuel2->
 findFuel fuel1 ids j lo hi=findFuel fuel2 ids j lo hi.
Proof.
 induction fuel1 as[|fuel1 IH];intros fuel2 ids j lo hi Enough1 Enough2.
 - destruct fuel2 as[|fuel2];[reflexivity|];cbn[findFuel];assert(Stop:(lo<?hi)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct fuel2 as[|fuel2].
   + cbn[findFuel];assert(Stop:(lo<?hi)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[findFuel];destruct(lo<?hi)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance.
     pose proof(midpoint lo hi Advance)as Middle.
     destruct(nth((lo+hi)/2)ids 0<?j);apply IH;lia.
Qed.
Theorem source ids j lo hi:keysFind ids j lo hi=
 if lo<?hi then let mid:=(lo+hi)/2 in
 if nth mid ids 0<?j then keysFind ids j(S mid)hi else keysFind ids j lo mid else lo.
Proof.
 unfold keysFind at 1;rewrite(fuel_irrelevant(hi-lo)(S(hi-lo))ids j lo hi)by lia;cbn[findFuel].
 destruct(lo<?hi)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;pose proof(midpoint lo hi Advance)as Middle.
 destruct(nth((lo+hi)/2)ids 0<?j);apply fuel_irrelevant;lia.
Qed.
End ExportRoundsKeys.
Print Assumptions ExportRoundsKeys.source.
