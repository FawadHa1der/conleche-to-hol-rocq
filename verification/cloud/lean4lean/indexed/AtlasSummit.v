(** Which split is hardest for the optimal fixed list? The depth
    budget is shared across candidates of the same width. *)
From Stdlib Require Import Arith Lia Bool.
From Joint Require Import WindowCount AtlasBounds MenuEnds MenuSummit.
From Joint Require MenuTies MenuSlope.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition hardest D l r :=
  forall h k, width h k=width l r -> cost h k D<=cost l r D.

Lemma formula h k D : S (S (width h k))<=D -> cost h k D=deep h k.
Proof.
  intro room. unfold cost,deep. destruct (Nat.eqb_spec h 0);[subst;reflexivity|].
  rewrite (proj2 (Nat.leb_gt D (width h k)) ltac:(lia)),
    (proj2 (Nat.eqb_neq D (S (width h k))) ltac:(lia)). reflexivity.
Qed.

Lemma convert D l r : S (S (width l r))<=D ->
  (hardest D l r <-> best l r).
Proof.
  intro room. unfold hardest,best,width in *. split;intros ok h k same.
  - rewrite <-(@formula h k D),<-(@formula l r D);unfold width;try lia. apply ok;lia.
  - rewrite !formula by (unfold width;lia). apply ok;lia.
Qed.

Theorem optimum D l r : 4<=width l r -> S (S (width l r))<=D ->
  (hardest D l r <-> test l r).
Proof. intros. rewrite convert by assumption. apply criterion. unfold width in *. lia. Qed.

Theorem equal_maxima D h k l r :
  4<=width h k -> S (S (width h k))<=D -> width h k=width l r -> h<l ->
  (hardest D h k /\ hardest D l r <->
    l=S h /\ 0<h /\ exists j,h+12=2^j /\ k=h-1+j).
Proof.
  intros size room eq lt. rewrite !convert by (rewrite <-?eq;assumption).
  rewrite <-MenuTies.powers. apply MenuTies.tie;unfold width in *;lia.
Qed.

Theorem infinitely_many j D : 4<=j ->
  let h:=2^j-12 in let r:=h-2+j in S (S (width h (S r)))<=D ->
    hardest D h (S r) /\ hardest D (S h) r.
Proof.
  intros bound h r room. rewrite !convert by (unfold width in *;lia).
  exact (@MenuTies.family j bound).
Qed.

Print Assumptions formula.
Print Assumptions convert.
Print Assumptions optimum.
Print Assumptions equal_maxima.
Print Assumptions infinitely_many.
