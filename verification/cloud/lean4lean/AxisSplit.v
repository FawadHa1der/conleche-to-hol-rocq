(** The actual comparison's parameter splits introduce stable arms. *)
From Stdlib Require Import List Bool Arith PeanoNat ZArith Lia.
From ConLeche Require Import Syntax LevelCompare.
From Joint Require Import Axis.
Import ListNotations UniverseCompare.
Unset Implicit Arguments.

Lemma stable_combining p u v flag :
  stable p flag u = true -> stable p flag v = true ->
  stable p flag (Level_combining u v) = true.
Proof.
  revert flag v. induction u as [|u IH|a A b B|a A b B|q];
    intros flag v; destruct v; cbn [Level_combining stable];
    intros H K; try assumption; try reflexivity; try (apply andb_true_iff; tauto).
  now apply IH.
Qed.

Lemma stable_simplify p t flag :
  stable p flag t = true -> stable p flag (Level_simplify t) = true.
Proof.
  revert flag. induction t as [|a IH|a A b B|a A b B|q];
    intro flag; cbn [stable Level_simplify].
  - auto.
  - apply IH.
  - rewrite andb_true_iff. intros [Ha Hb]. apply stable_combining; auto.
  - rewrite andb_true_iff. intros [Ha Hb].
    specialize (A flag Ha). specialize (B true Hb).
    pose proof (stable_weaken p _ flag B) as C.
    destruct (Level_eqb (Level_simplify a) LZero ||
              Level_eqb (Level_simplify a) (LSucc LZero)); [exact C|].
    destruct (Level_simplify b).
    + reflexivity.
    + now apply stable_combining.
    + apply andb_true_iff. split; assumption.
    + apply andb_true_iff. split; assumption.
    + apply andb_true_iff. split; assumption.
  - auto.
Qed.

Lemma stable_substitution p t replacement flag :
  stable p true replacement = true ->
  stable p flag (subst [p] [replacement] t) = true.
Proof.
  intro OK. revert flag. induction t as [|a IH|a A b B|a A b B|q];
    intro flag; cbn [subst substGo stable].
  - reflexivity.
  - apply IH.
  - rewrite A, B. reflexivity.
  - rewrite A, B. reflexivity.
  - destruct (Name_eqb p q) eqn:E.
    + now apply stable_weaken.
    + cbn [stable]. rewrite E, andb_false_r. reflexivity.
Qed.

Theorem split_stable p t :
  stable p false (Level_simplify (subst [p] [LZero] t)) = true /\
  stable p false (Level_simplify (subst [p] [LSucc (LParam p)] t)) = true.
Proof.
  split; apply stable_simplify; apply stable_substitution; reflexivity.
Qed.

Theorem split_arm p t replacement a b d :
  (replacement = LZero \/ replacement = LSucc (LParam p)) ->
  Level_simplify (subst [p] [replacement] t) = LMax a b ->
  (LeqSem (LParam p) (LMax a b) d <->
   LeqSem (LParam p) a d \/ LeqSem (LParam p) b d).
Proof.
  intros Cases Shape. apply stable_arm. rewrite <- Shape.
  destruct (split_stable p t) as [H K]. destruct Cases; subst replacement; assumption.
Qed.

Print Assumptions split_stable.
Print Assumptions split_arm.
