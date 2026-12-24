(** The right spine of a bottom-labelled tree ends in imax 1 0.
    Its internal universe is generally different syntax from the
    doubled shape level. Normalization agrees at every fuel and
    offset, including exhaustion. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Universes.
From Joint Require Import ShapeBase Arrows AtomView.
From Joint Require ShapeLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint rank (a:Arrows.tree) : level :=
  match a with
  | Arrows.leaf _ => LIMax (LSucc LZero) LZero
  | arr x y => LIMax (rank x) (rank y)
  end.

Lemma clean a : level_has_meta (rank a)=false.
Proof. induction a;[reflexivity|]. cbn [rank level_has_meta]. now rewrite IHa1,IHa2. Qed.

Lemma well a ps : level_wf ps (rank a)=true.
Proof. induction a;[reflexivity|]. cbn [rank level_wf]. now rewrite IHa1,IHa2. Qed.

Lemma checked a : check_level [] (rank a)=Accept tt.
Proof. unfold check_level. now rewrite clean,well. Qed.

Lemma spine a x y z f p k :
  normalize_aux f (LIMax x (rank a)) p k =
  normalize_aux f (LIMax y (LIMax z (univ (shape a)))) p k.
Proof.
  revert x y z f. induction a as [i|l _ r ih];intros x y z [|f];try reflexivity.
  - destruct f;reflexivity.
  - cbn [rank shape univ normalize_aux]. f_equal.
    + exact (ih x y (univ (shape l)) f).
    + exact (ih (rank l) z (univ (shape l)) f).
Qed.

Theorem normal a f p k :
  normalize_aux f (rank a) p k = normalize_aux f (kind (shape a)) p k.
Proof.
  destruct a as [i|l r].
  - destruct f;reflexivity.
  - exact (spine r (rank l) (univ (shape (arr l r))) (univ (shape l)) f p k).
Qed.

Lemma same a f :
  normalize_level f (rank a)=normalize_level f (kind (shape a)).
Proof.
  unfold normalize_level. rewrite clean. unfold kind at 1. rewrite ShapeLevel.clean. apply normal.
Qed.

Lemma next a f :
  normalize_level f (LSucc (rank a))=normalize_level f (LSucc (kind (shape a))).
Proof.
  unfold normalize_level. cbn [level_has_meta]. rewrite clean. unfold kind at 1.
  rewrite ShapeLevel.clean. destruct f;[reflexivity|]. apply normal.
Qed.

Theorem zero a f :
  level_equiv f (rank a) LZero =
    if S (right_depth (shape a)) <=? f then Accept true else Decline OutOfFuel.
Proof. unfold level_equiv. rewrite same. apply ShapeLevel.zero. Qed.

Theorem higher a f :
  level_equiv f (LSucc (rank a)) LZero =
    if 2 + right_depth (shape a) <=? f then Accept false else Decline OutOfFuel.
Proof. unfold level_equiv. rewrite next. apply ShapeLevel.higher. Qed.

Print Assumptions checked.
Print Assumptions spine.
Print Assumptions normal.
Print Assumptions zero.
Print Assumptions higher.
