(** Exact monotone cursor advancement used while publishing page slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsAdvance.
Fixpoint fuel steps starts n j c:=match steps with
 |0=>c|S steps=>if(S c<?n)&&(nth(S c)starts 0<=?j)then fuel steps starts n j(S c)else c end.
Definition adv starts n j c:=fuel(n-c)starts n j c.
Lemma irrelevant steps1:forall steps2 starts n j c,n-c<=steps1->n-c<=steps2->
 fuel steps1 starts n j c=fuel steps2 starts n j c.
Proof.
 induction steps1 as[|steps1 IH];intros steps2 starts n j c Enough1 Enough2.
 - destruct steps2;[reflexivity|];cbn[fuel];assert(Stop:(S c<?n)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
 - destruct steps2.
   + cbn[fuel];assert(Stop:(S c<?n)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;reflexivity.
   + cbn[fuel];destruct((S c<?n)&&(nth(S c)starts 0<=?j))eqn:Advance;[|reflexivity].
     apply Bool.andb_true_iff in Advance as[Range Eligible];apply Nat.ltb_lt in Range;apply IH;lia.
Qed.
Theorem source starts n j c:adv starts n j c=
 if(S c<?n)&&(nth(S c)starts 0<=?j)then adv starts n j(S c)else c.
Proof.
 unfold adv at 1;rewrite(irrelevant(n-c)(S(n-c))starts n j c)by lia;cbn[fuel].
 destruct((S c<?n)&&(nth(S c)starts 0<=?j))eqn:Advance;[|reflexivity].
 apply Bool.andb_true_iff in Advance as[Range Eligible];apply Nat.ltb_lt in Range;apply irrelevant;lia.
Qed.
Lemma fuel_bounds steps:forall starts n j c,c<=fuel steps starts n j c/\(c<n->fuel steps starts n j c<n).
Proof.
 induction steps as[|steps IH];intros starts n j c;cbn[fuel];[lia|].
 destruct((S c<?n)&&(nth(S c)starts 0<=?j))eqn:Advance;[|lia].
 apply Bool.andb_true_iff in Advance as[Range Eligible];apply Nat.ltb_lt in Range.
 pose proof(IH starts n j(S c));lia.
Qed.
Theorem bounds starts n j c:c<=adv starts n j c/\(c<n->adv starts n j c<n).
Proof. apply fuel_bounds. Qed.
End ExportRoundsAdvance.
Print Assumptions ExportRoundsAdvance.source.
