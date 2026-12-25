(** The sharp worst-case loss from requiring a fixed list, over ALL
    marker counts, outside counts and depth budgets. *)
From Stdlib Require Import Arith Lia Bool.
From Joint Require Import WindowCount AtlasBounds.
From Joint Require WindowExact WindowExactCount FlatPrice FlatCost RangeTotal
  MenuCount MenuGap MarkerSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Local Abbreviation tree := RangeTotal.cost.

Lemma linear h k D : h=0 \/ D<=width h k ->
  cost h k D<2*tree h k D.
Proof.
  intro small.
  assert (e:(h=?0) || (D<=?width h k)=true).
  { rewrite orb_true_iff,Nat.eqb_eq,Nat.leb_le. exact small. }
  unfold cost,tree. rewrite e. unfold FlatPrice.cost,FlatPrice.extra,FlatCost.cost,width.
  destruct (Nat.eqb_spec h 0),(D=?0),((1<?h)&&(0<?k));lia.
Qed.

Lemma single h : 0<h -> h<MarkerSplit.charge h 1.
Proof.
  intro pos. assert (le:h+1<=2^h).
  { induction pos;[cbn;lia|]. rewrite Nat.pow_succ_r by lia. lia. }
  unfold MarkerSplit.charge,WindowExactCount.charge,WindowExact.choices.
  change (2^1-1) with 1. nia.
Qed.

Lemma boundary h k D : (0<h /\ width h k<D) -> k<2 \/ D=S (width h k) ->
  cost h k D<2*tree h k D.
Proof.
  intros [pos deep] edge. rewrite MenuGap.adaptive by lia.
  unfold cost. rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)),
    (proj2 (Nat.leb_gt D (width h k)) deep). cbn [orb].
  destruct (Nat.eqb_spec k 0) as [->|live].
  - destruct (h=?1);lia.
  - destruct (Nat.eqb_spec D (S (width h k))) as [->|next];[lia|].
    destruct (Nat.eqb_spec k 1) as [->|many];[pose proof (single pos)|];lia.
Qed.

Lemma large h k D : 0<h -> 2<=k -> S (S (width h k))<=D ->
  cost h k D=MenuCount.price h k.
Proof.
  intros pos many deep. unfold cost.
  rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)),
    (proj2 (Nat.leb_gt D (width h k)) ltac:(lia)),(proj2 (Nat.eqb_neq k 0) ltac:(lia)),
    (proj2 (Nat.eqb_neq D (S (width h k))) ltac:(lia)),
    (proj2 (Nat.eqb_neq k 1) ltac:(lia)). reflexivity.
Qed.

Theorem dichotomy h k D :
  (h=1 /\ 2<=k /\ S (S (width h k))<=D /\ 2*tree h k D<cost h k D) \/
  (~(h=1 /\ 2<=k /\ S (S (width h k))<=D) /\ cost h k D<2*tree h k D).
Proof.
  destruct (Nat.eq_dec h 0),(le_dec D (width h k));try (right;split;[lia|apply linear;lia]).
  destruct (le_dec 2 k),(le_dec (S (S (width h k))) D);
    try (right;split;[lia|apply boundary;lia]).
  rewrite large by lia. pose proof (@MenuGap.crossover h k D ltac:(lia) ltac:(lia) ltac:(lia)) as gap.
  destruct (Nat.eqb_spec h 1);[left|right];repeat split;lia.
Qed.

Theorem maximum h k D :
  81*cost h k D<=209*tree h k D /\
  (81*cost h k D=209*tree h k D <-> h=1 /\ k=4 /\ 8<=D).
Proof.
  destruct (dichotomy h k D) as [[one [many [deep _]]]|[other lt]].
  - rewrite large by lia. destruct (@MenuGap.sharp h k D ltac:(lia) many deep) as [le eq].
    split;[exact le|]. rewrite eq. unfold width in deep. lia.
  - assert (impossible:~(h=1 /\ k=4 /\ 8<=D)) by (unfold width in other;lia).
    split;[lia|split;lia].
Qed.

Example peak : cost 1 4 8=209 /\ tree 1 4 8=81.
Proof. split;reflexivity. Qed.

Print Assumptions linear.
Print Assumptions single.
Print Assumptions boundary.
Print Assumptions large.
Print Assumptions dichotomy.
Print Assumptions maximum.
Print Assumptions peak.
