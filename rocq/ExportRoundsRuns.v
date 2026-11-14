(** Exact source finished-table runs and binary search, including its measured
    termination. Missing run defaults are the source zero-valued record. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsRuns.
Record Run:=mkRun{first:nat;ending:nat;rankStart:nat}.
Definition default:=mkRun 0 0 0.
Definition rank r j:=if(first r<=?j)&&(j<?ending r)then Some(rankStart r+(j-first r))else None.
Fixpoint findFuel fuel(rs:list Run)j lo hi:=match fuel with
 |0=>lo|S fuel=>if S lo<?hi then let mid:=(lo+hi)/2 in
   if first(nth mid rs default)<=?j then findFuel fuel rs j mid hi else findFuel fuel rs j lo mid
   else lo end.
Definition runFind rs j lo hi:=findFuel(hi-lo)rs j lo hi.
Lemma midpoint lo hi:S lo<hi->lo<(lo+hi)/2<hi.
Proof.
 intro Range;pose proof(Nat.div_mod(lo+hi)2 ltac:(lia))as Div;
 pose proof(Nat.mod_upper_bound(lo+hi)2 ltac:(lia))as Rem;nia.
Qed.
Theorem fuel_irrelevant fuel1:forall fuel2 rs j lo hi,hi-lo<=fuel1->hi-lo<=fuel2->
 findFuel fuel1 rs j lo hi=findFuel fuel2 rs j lo hi.
Proof.
 induction fuel1 as[|fuel1 IH];intros fuel2 rs j lo hi Enough1 Enough2.
 - destruct fuel2 as[|fuel2];[reflexivity|];cbn[findFuel];assert(Stop:(S lo<?hi)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct fuel2 as[|fuel2].
   + cbn[findFuel];assert(Stop:(S lo<?hi)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[findFuel];destruct(S lo<?hi)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance.
     pose proof(midpoint lo hi Advance)as Middle.
     destruct(first(nth((lo+hi)/2)rs default)<=?j);apply IH;lia.
Qed.
Theorem source rs j lo hi:runFind rs j lo hi=
 if S lo<?hi then let mid:=(lo+hi)/2 in
 if first(nth mid rs default)<=?j then runFind rs j mid hi else runFind rs j lo mid else lo.
Proof.
 unfold runFind at 1;rewrite(fuel_irrelevant(hi-lo)(S(hi-lo))rs j lo hi)by lia;cbn[findFuel].
 destruct(S lo<?hi)eqn:Advance;[|reflexivity];apply Nat.ltb_lt in Advance;pose proof(midpoint lo hi Advance)as Middle.
 destruct(first(nth((lo+hi)/2)rs default)<=?j);apply fuel_irrelevant;lia.
Qed.
Lemma fuel_bounds fuel:forall rs j lo hi,lo<hi->hi-lo<=fuel->lo<=findFuel fuel rs j lo hi<hi.
Proof.
 induction fuel as[|fuel IH];intros rs j lo hi Range Enough;[lia|];cbn[findFuel].
 destruct(S lo<?hi)eqn:Advance;[|lia];apply Nat.ltb_lt in Advance;pose proof(midpoint lo hi Advance)as Middle.
 destruct(first(nth((lo+hi)/2)rs default)<=?j).
 - pose proof(IH rs j((lo+hi)/2)hi ltac:(lia)ltac:(lia));lia.
 - pose proof(IH rs j lo((lo+hi)/2)ltac:(lia)ltac:(lia));lia.
Qed.
Theorem bounds rs j lo hi:lo<hi->lo<=runFind rs j lo hi<hi.
Proof. intro Range;apply fuel_bounds;lia. Qed.
Theorem rank_present r j n:rank r j=Some n->first r<=j<ending r/\n=rankStart r+(j-first r).
Proof.
 unfold rank;destruct((first r<=?j)&&(j<?ending r))eqn:Inside;[|discriminate].
 apply Bool.andb_true_iff in Inside as[Low High];apply Nat.leb_le in Low;apply Nat.ltb_lt in High.
 intro Equal;inversion Equal;auto.
Qed.
End ExportRoundsRuns.
Print Assumptions ExportRoundsRuns.source.
Print Assumptions ExportRoundsRuns.bounds.
