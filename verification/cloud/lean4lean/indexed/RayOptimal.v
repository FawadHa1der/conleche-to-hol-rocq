(** Every label forces a disjoint observation. Upper and lower bounds
    coincide as soon as the tested class includes depth two. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LevelAxis LevelTable RayLabels RaySeparate AffineGrid.

Definition hit U (p:label) xs :=
  vlevel_eval xs (floor (fst p) (snd p) U) <>
  vlevel_eval xs (other (fst p) (snd p) U).

Lemma sample U ys k : In (ys,k) (labels U) -> hit U (ys,k) (point 2 (ys,k)).
Proof.
  rewrite member. intros [small good]. unfold hit. cbn [fst snd]. apply iff_hit.
  destruct k as [i|].
  - destruct good as [ok pos].
    change (1 < atn (set_at i 2 ys) i /\ forall j, j < U -> (i =? j) = false ->
      atn (set_at i 2 ys) j < atn (set_at i 2 ys) i /\
      (atn (set_at i 2 ys) j = 0 <-> atn ys j = 0)).
    rewrite look,Nat.eqb_refl by assumption. split;[lia|].
    intros j lt off. apply Nat.eqb_neq in off. rewrite look by assumption.
    destruct (Nat.eqb_spec j i);pose proof (bit j small);lia.
  - split;[exact (Nat.lt_succ_diag_r _)|]. intros j lt _.
    change (atn ys j < 2 /\ (atn ys j = 0 <-> atn ys j = 0)).
    pose proof (bit j small). lia.
Qed.

Lemma matches U ys k xs : In (ys,k) (labels U) -> hit U (ys,k) xs ->
  mask U xs ys.
Proof.
  rewrite member. intros [_ valid] ok. apply iff_hit in ok as [gt all].
  intros j lt. destruct k as [i|];[|exact (proj2 (all j lt eq_refl))].
  change (1 < atn xs i) in gt. destruct (Nat.eqb_spec i j) as [->|ne];[lia|].
  exact (proj2 (all j lt (proj2 (Nat.eqb_neq _ _) ne))).
Qed.

Lemma exclusive U p q xs : In p (labels U) -> In q (labels U) ->
  hit U p xs -> hit U q xs -> p = q.
Proof.
  destruct p as [ys k],q as [zs l]. intros a b h j.
  pose proof (matches a h) as left. pose proof (matches b j) as right.
  apply member in a as [g k']. apply member in b as [f l'].
  assert (same : ys = zs).
  { pose proof (proj1 (grid_exact _ _ _) g) as [ly _].
    pose proof (proj1 (grid_exact _ _ _) f) as [lz _].
    apply (nth_ext _ _ 0 0);[lia|]. intros i lt.
    pose proof (bit i g). pose proof (bit i f).
    specialize (left i ltac:(lia)). specialize (right i ltac:(lia)). unfold atn in *. lia. }
  subst zs. f_equal. apply iff_hit in h as [u high]. apply iff_hit in j as [v low].
  destruct k as [i|],l as [t|];cbn [fst snd skip RaySeparate.high vlevel_eval] in *;unfold atn in *.
  - destruct (Nat.eqb_spec i t) as [->|ne];[reflexivity|].
    specialize (high t (proj1 l') (proj2 (Nat.eqb_neq _ _) ne)).
    specialize (low i (proj1 k') (proj2 (Nat.eqb_neq _ _) (not_eq_sym ne))). lia.
  - specialize (low i (proj1 k') eq_refl). lia.
  - specialize (high t (proj1 l') eq_refl). lia.
  - reflexivity.
Qed.

Lemma covers U d tests : 2 <= d -> complete U d tests ->
  forall p, In p (labels U) -> exists xs, In xs tests /\ hit U p xs.
Proof.
  intros enough all [ys k] mem.
  assert (ok : vlevel_wf U (high k)).
  { pose proof (proj1 (member _ _ _) mem) as [_ good]. destruct k;[exact (proj1 good)|exact I]. }
  destruct (@legal ys k U U (le_n _) ok) as (a & b & c & e).
  set (l := floor ys k U). set (r := other ys k U).
  destruct (forallb (fun xs => vlevel_eval xs l =? vlevel_eval xs r) tests) eqn:test.
  - exfalso. apply (sample mem).
    apply (@all l r a (conj a b) (Nat.le_trans _ _ _ c enough)
      ltac:(unfold r,other;cbn [depth];lia)).
    intros xs m. apply Nat.eqb_eq. apply (proj1 (forallb_forall _ _) test xs m).
  - apply Bool.not_true_iff_false in test.
    assert (existsb (fun xs => negb (vlevel_eval xs l =? vlevel_eval xs r)) tests = true) as some.
    { rewrite existsb_exists. clear -test.
      induction tests as [|x xs ih];[contradiction|]. cbn [forallb] in test.
      destruct (vlevel_eval x l =? vlevel_eval x r) eqn:q.
      - destruct (ih test) as [w [p a]]. exists w. split;[now right|assumption].
      - exists x. split;[now left|now rewrite q]. }
    apply existsb_exists in some as [xs [m eq]]. exists xs. split;[exact m|].
    apply negb_true_iff,Nat.eqb_neq in eq. exact eq.
Qed.

Lemma lower U tests :
  (forall p, In p (labels U) -> exists xs, In xs tests /\ hit U p xs) ->
  length (labels U) <= length tests.
Proof.
  pose proof (distinct U) as nd.
  enough (aux : forall ps, NoDup ps -> incl ps (labels U) -> forall zs,
      (forall p, In p ps -> exists xs, In xs zs /\ hit U p xs) ->
      length ps <= length zs) by exact (aux _ nd (incl_refl _) _).
  intros ps clean. induction clean as [|p ps fresh _ ih];intros sub zs cover;
    [apply Nat.le_0_l|].
  destruct (cover p (or_introl eq_refl)) as [xs [m hx]].
  apply in_split in m as [before [after ->]].
  assert (tail : incl ps (labels U)) by (intros q e;apply sub;now right).
  assert (size : length ps <= length (before ++ after)).
  { apply (ih tail). intros q e.
    destruct (cover q (or_intror e)) as [ys [z hy]].
    exists ys. split;[|exact hy]. apply in_app_iff in z. apply in_app_iff.
    destruct z as [m|[eq|m]];try tauto. subst ys.
    exfalso. apply fresh. rewrite (exclusive (sub _ (or_introl eq_refl)) (tail q e) hx hy).
    exact e. }
  rewrite length_app in *. cbn [length]. lia.
Qed.

Theorem optimal U d : 2 <= d ->
  complete U d (suite U d) /\
  length (suite U d) = 2^U + U * 2^(U-1) /\
  forall tests, complete U d tests -> length (suite U d) <= length tests.
Proof.
  intro bound. split;[apply enough|]. unfold suite. rewrite length_map.
  split;[apply count|]. intros tests ok. apply lower. exact (covers bound ok).
Qed.

Print Assumptions sample.
Print Assumptions matches.
Print Assumptions exclusive.
Print Assumptions covers.
Print Assumptions lower.
Print Assumptions optimal.
