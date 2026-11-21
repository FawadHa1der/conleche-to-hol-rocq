(** The median preparation leaves a non-smaller element strictly before
    hi whenever lo<hi. The scan cannot consume every position as a
    smaller element, so the source's inclusive left recursion shrinks. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyQSort SourceDependencySortSwap SourceDependencySwapValues.
Unset Implicit Arguments.
Module SourceDependencyPivotBounds.
Module Q:=SourceDependencyQSort.
Module S:=SourceDependencySortSwap.
Module V:=SourceDependencySwapValues.
Lemma midpoint lo hi:lo<hi->lo<=(lo+hi)/2 /\ (lo+hi)/2<hi.
Proof.
 intro Bound;pose proof(Nat.div_mod(lo+hi)2 ltac:(lia));pose proof(Nat.mod_upper_bound(lo+hi)2 ltac:(lia));lia.
Qed.
Lemma median_witness xs lo hi:lo<hi->hi<length xs->
 nth hi(Q.median xs lo hi)0<=nth((lo+hi)/2)(Q.median xs lo hi)0.
Proof.
 intros Bound Inside;destruct(midpoint lo hi Bound)as[Low High].
 set(mid:=(lo+hi)/2);set(before:=Q.swapIf(Q.swapIf xs mid lo)hi lo).
 assert(Size:length before=length xs).
 {unfold before;rewrite(Permutation_length(Q.swapIf_perm(Q.swapIf xs mid lo)hi lo)),(Permutation_length(Q.swapIf_perm xs mid lo));reflexivity. }
 change(nth hi(Q.swapIf before mid hi)0<=nth mid(Q.swapIf before mid hi)0).
 unfold Q.swapIf;destruct(nth mid before 0<?nth hi before 0)eqn:Less.
 - rewrite !V.value by(unfold mid in *;lia).
   assert(Different:(hi=?mid)=false)by(apply Nat.eqb_neq;unfold mid;lia).
   rewrite Different,!Nat.eqb_refl;apply Nat.ltb_lt in Less;lia.
 - apply Nat.ltb_ge in Less;exact Less.
Qed.
Lemma scan_misses fuel:forall xs pivot i k hi witness,
 i<=k->k<=witness->witness<k+fuel->witness<length xs->pivot<=nth witness xs 0->
 fst(Q.scan fuel xs pivot i k hi)<i+fuel.
Proof.
 induction fuel;intros xs pivot i k hi witness Order Lower Upper Inside NotLess;[lia|].
 cbn[Q.scan];destruct(nth k xs 0<?pivot)eqn:Less.
 - apply Nat.ltb_lt in Less.
   assert(Different:k<witness)by(destruct(Nat.eq_dec k witness)as[->|NotEqual];lia).
   assert(Kept:nth witness(S.swap nat xs i k)0=nth witness xs 0).
   {rewrite V.value by lia.
    assert(NotK:(witness=?k)=false)by(apply Nat.eqb_neq;lia).
    assert(NotI:(witness=?i)=false)by(apply Nat.eqb_neq;lia).
    rewrite NotK,NotI;reflexivity. }
   pose proof(IHfuel(S.swap nat xs i k)pivot(S i)(S k)hi witness ltac:(lia)ltac:(lia)ltac:(lia)
    ltac:(rewrite S.size;exact Inside)ltac:(rewrite Kept;exact NotLess))as Bound;lia.
 - destruct(Q.scan_bounds fuel xs pivot i(S k)hi);lia.
Qed.
Theorem strict xs lo hi:lo<hi->hi<length xs->fst(Q.partition xs lo hi)<hi.
Proof.
 intros Bound Inside;destruct(midpoint lo hi Bound)as[Low High].
 pose proof(median_witness xs lo hi Bound Inside)as Witness.
 assert(Size:length(Q.median xs lo hi)=length xs)by(apply Permutation_length;apply Q.median_perm).
 unfold Q.partition;pose proof(scan_misses(hi-lo)(Q.median xs lo hi)(nth hi(Q.median xs lo hi)0)lo lo hi((lo+hi)/2)
  ltac:(lia)Low ltac:(lia)ltac:(rewrite Size;lia)Witness)as Strict;lia.
Qed.
End SourceDependencyPivotBounds.
Print Assumptions SourceDependencyPivotBounds.strict.
