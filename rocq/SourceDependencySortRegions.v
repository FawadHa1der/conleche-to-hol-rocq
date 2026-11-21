(** Bounded swaps preserve values outside their interval and preserve
    any predicate shared by all values in a containing interval. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyQSort SourceDependencySortSwap SourceDependencySwapValues SourceDependencyScanInvariant.
Unset Implicit Arguments.
Module SourceDependencySortRegions.
Module Q:=SourceDependencyQSort.
Module S:=SourceDependencySortSwap.
Module V:=SourceDependencySwapValues.
Module I:=SourceDependencyScanInvariant.
Definition Outside xs ys lo hi:=forall j,j<lo \/ hi<j->nth j ys 0=nth j xs 0.
Lemma swap_frame xs lo hi i k:lo<=i->i<=hi->lo<=k->k<=hi->hi<length xs->Outside xs(S.swap nat xs i k)lo hi.
Proof.
 intros LI IH LK KH Bound j Apart;rewrite V.value by lia.
 assert(JK:(j=?k)=false)by(apply Nat.eqb_neq;lia).
 assert(JI:(j=?i)=false)by(apply Nat.eqb_neq;lia).
 rewrite JK,JI;reflexivity.
Qed.
Lemma swap_region xs a b i k P:a<=i->i<b->a<=k->k<b->i<length xs->k<length xs->
 I.Region xs a b P->I.Region(S.swap nat xs i k)a b P.
Proof.
 intros AI IB AK KB IL KL All j Lower Upper;rewrite V.value by assumption.
 destruct(j=?k);[apply All;assumption|destruct(j=?i);apply All;assumption].
Qed.
Lemma conditional_frame xs lo hi i k:lo<=i->i<=hi->lo<=k->k<=hi->hi<length xs->Outside xs(Q.swapIf xs i k)lo hi.
Proof. intros;unfold Q.swapIf;destruct(nth i xs 0<?nth k xs 0);[apply swap_frame;assumption|intros j Apart;reflexivity]. Qed.
Lemma conditional_region xs a b i k P:a<=i->i<b->a<=k->k<b->i<length xs->k<length xs->
 I.Region xs a b P->I.Region(Q.swapIf xs i k)a b P.
Proof. intros;unfold Q.swapIf;destruct(nth i xs 0<?nth k xs 0);[apply swap_region;assumption|assumption]. Qed.
Lemma middle lo hi:lo<=hi->lo<=(lo+hi)/2 /\ (lo+hi)/2<=hi.
Proof. intro Bound;pose proof(Nat.div_mod(lo+hi)2 ltac:(lia));pose proof(Nat.mod_upper_bound(lo+hi)2 ltac:(lia));lia. Qed.
Theorem median_frame xs lo hi:lo<=hi->hi<length xs->Outside xs(Q.median xs lo hi)lo hi.
Proof.
 intros Bound Inside;destruct(middle lo hi Bound)as[Low High];unfold Q.median.
 intros j Apart;rewrite(conditional_frame(Q.swapIf(Q.swapIf xs((lo+hi)/2)lo)hi lo)lo hi((lo+hi)/2)hi)
  by(try lia;try exact Apart;repeat rewrite(Permutation_length(Q.swapIf_perm _ _ _));exact Inside).
 rewrite(conditional_frame(Q.swapIf xs((lo+hi)/2)lo)lo hi hi lo)
  by(try lia;try exact Apart;rewrite(Permutation_length(Q.swapIf_perm _ _ _));exact Inside).
 exact(conditional_frame xs lo hi((lo+hi)/2)lo Low High(Nat.le_refl lo)Bound Inside j Apart).
Qed.
Theorem median_region xs lo hi a b P:lo<=hi->hi<length xs->a<=lo->hi<b->
 I.Region xs a b P->I.Region(Q.median xs lo hi)a b P.
Proof.
 intros Bound Inside Lower Upper All;destruct(middle lo hi Bound)as[Low High];unfold Q.median.
 apply conditional_region;try(repeat rewrite(Permutation_length(Q.swapIf_perm _ _ _));lia).
 apply conditional_region;try(repeat rewrite(Permutation_length(Q.swapIf_perm _ _ _));lia).
 apply conditional_region;try lia;exact All.
Qed.
End SourceDependencySortRegions.
Print Assumptions SourceDependencySortRegions.median_region.
