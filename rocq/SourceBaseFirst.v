(** Exact first-occurrence lookup of the actual shard insertion fold.
    Duplicate predictions keep the earliest entry; they are not discarded
    by an assumed uniqueness property. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceBaseInsert.
Import ListNotations SourceDeferredBase SourceBaseInsert.
Unset Implicit Arguments.
Module SourceBaseFirst.
Definition candidate(slots:PredictedSlots)off i n:=match nth_error slots(off+i)with
|None=>None|Some(key,pos)=>if Name_eqb key n then Some(off+i,pos)else None end.
Fixpoint first slots off cs n:=match cs with[]=>None|i::rest=>
 match candidate slots off i n with Some value=>Some value|None=>first slots off rest n end end.
Lemma step_lookup slots off m i n:get(step slots off m i)n=
 match get m n with Some value=>Some value|None=>candidate slots off i n end.
Proof.
 unfold step,candidate;destruct(nth_error slots(off+i))as[[key pos]|];[|destruct(get m n);reflexivity].
 rewrite get_insert;destruct(Name_eqb key n)eqn:Equal.
 - apply Name_eqb_eq in Equal;subst key;destruct(get m n);reflexivity.
 - destruct(get m n);reflexivity.
Qed.
Theorem inserted slots off cs:forall m n,get(shardInsert slots off cs m)n=
 match get m n with Some value=>Some value|None=>first slots off cs n end.
Proof.
 induction cs;intros m n;[cbn[shardInsert fold_left first];destruct(get m n);reflexivity|].
 change(get(shardInsert slots off cs(step slots off m a))n=match get m n with Some value=>Some value|None=>first slots off(a::cs)n end).
 rewrite IHcs,step_lookup;destruct(get m n);[reflexivity|].
 cbn[first];destruct(candidate slots off a n);reflexivity.
Qed.
Lemma append slots off xs:forall ys n,first slots off(xs++ys)n=
 match first slots off xs n with Some value=>Some value|None=>first slots off ys n end.
Proof. induction xs;intros;[reflexivity|cbn[first app];destruct(candidate slots off a n);[reflexivity|apply IHxs]]. Qed.
Theorem shifted slots off cs n:first slots off cs n=first slots 0(map(fun i=>off+i)cs)n.
Proof.
 induction cs;[reflexivity|cbn[first map];unfold candidate at 1 2;cbn[Nat.add];rewrite IHcs;reflexivity].
Qed.
End SourceBaseFirst.
Print Assumptions SourceBaseFirst.inserted.
Print Assumptions SourceBaseFirst.shifted.
