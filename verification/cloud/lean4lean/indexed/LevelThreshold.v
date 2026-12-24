(** The threshold for each public universe comparison, including
    the exact reply of the numerical plan from that fuel onward. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes UniverseSoundness SemanticModel.
From Joint Require Import UniverseCompleteness HiddenModel.
From Joint Require SupportJoint SupportSurvey.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require LevelNormalize LevelReflect WinnerExact.

Lemma clean ps u a : vlevel_of_level ps u = Some a -> level_has_meta u = false.
Proof.
  revert a. induction u;intros a r;cbn in *;try reflexivity;try discriminate.
  { destruct (vlevel_of_level ps u);[eapply IHu;reflexivity|discriminate]. }
  all: destruct (vlevel_of_level ps u1),(vlevel_of_level ps u2);try discriminate;
    apply orb_false_iff;split;[eapply IHu1|eapply IHu2];reflexivity.
Qed.

Definition fuel u v := Nat.max (LevelNormalize.cost u) (LevelNormalize.cost v).
Definition reply f u v bit : result bool :=
  if fuel u v <=? f then Accept bit else Decline OutOfFuel.

Theorem exact ps u v a b f :
  vlevel_of_level ps u = Some a -> vlevel_of_level ps v = Some b ->
  level_equiv f u v = reply f u v (run (SupportJoint.compare (length ps) a) b) /\
  level_le f u v = reply f u v (run (SupportJoint.compare (length ps) (VLMax a b)) b).
Proof.
  intros ru rv.
  destruct (LevelNormalize.threshold (@clean ps u a ru)) as [xs left].
  destruct (LevelNormalize.threshold (@clean ps v b rv)) as [ys right].
  unfold reply,fuel. specialize (left f). specialize (right f).
  destruct (Nat.leb_spec (LevelNormalize.cost u) f),
    (Nat.leb_spec (LevelNormalize.cost v) f),
    (Nat.leb_spec (Nat.max (LevelNormalize.cost u) (LevelNormalize.cost v)) f);try lia;
    try (unfold level_equiv,level_le;rewrite left,right;split;reflexivity).
  assert (same : level_equiv f u v = Accept (sublevels_le xs ys && sublevels_le ys xs))
    by (unfold level_equiv;now rewrite left,right).
  assert (le : level_le f u v = Accept (sublevels_le xs ys))
    by (unfold level_le;now rewrite left,right).
  rewrite same,le. split;f_equal.
  - exact (@LevelReflect.equivalence ps u v a b ru rv f _ same).
  - exact (@LevelReflect.dominance ps u v a b ru rv f _ le).
Qed.

Theorem checked ps u v f :
  check_level ps u = Accept tt -> check_level ps v = Accept tt ->
  exists a b, vlevel_of_level ps u = Some a /\ vlevel_of_level ps v = Some b /\
    level_equiv f u v = reply f u v (run (SupportJoint.compare (length ps) a) b).
Proof.
  intros x y. destruct (@check_level_sound_vlevel ps u x) as [a [ra _]].
  destruct (@check_level_sound_vlevel ps v y) as [b [rb _]].
  exists a,b. exact (conj ra (conj rb (proj1 (@exact ps u v a b f ra rb)))).
Qed.

Print Assumptions clean.
Print Assumptions exact.
Print Assumptions checked.
