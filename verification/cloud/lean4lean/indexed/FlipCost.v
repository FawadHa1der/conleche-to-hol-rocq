(** Matching types and bounded syntactic equality in the ordinary image.
    Neither equality of atom indices nor typability is needed here. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.
From Joint Require AtomCompare.
From Joint Require Import AtomCost.
From Joint Require Import AtomInfer PrefixMatchBridge PrefixMatchStream LabelledProgram
  CallReader PrefixMatchAlias MotiveDeclHistory.
From Joint Require GateAdmit ShapeLevel MotiveDeclOpaque.
From Joint Require AtomCheck.
From Joint Require Import Universal AtomAdmit.
From Joint Require AtomBridge.
From Joint Require AtomProof.
From Joint Require AtomCongruence.

From Joint Require AtomEquality.
From Joint Require Import AtomPrice.
From Joint Require AtomRaw AtomTight AtomDecision.

Section Labels.
Variable bit : nat -> bool.

Lemma syntactic t u :
  expr_eqb (body bit t) (body bit u)=true -> body bit t=body bit u.
Proof.
  revert u. induction t as [i|x t ih|f jf a ja];intros [j|y u|g b];try discriminate.
  - intro eq. change ((i =? j)=true) in eq. apply Nat.eqb_eq in eq. now subst.
  - rewrite !AtomProof.lambda. cbn [expr_eqb]. rewrite Bool.andb_true_iff.
    intros [dom rest]. apply AtomView.eqb in dom.
    now rewrite (@AtomProof.paints bit x y dom),(ih _ rest).
  - change (body bit (Arrows.app ?x ?y)) with (EApp (body bit x) (body bit y)).
    cbn [expr_eqb]. rewrite Bool.andb_true_iff.
    intros [fn arg]. now rewrite (jf _ fn),(ja _ arg).
Qed.

Lemma shortcut t u :
  core_alpha_eq (body bit t) (body bit u)=true -> body bit t=body bit u.
Proof.
  unfold core_alpha_eq. destruct (core_alpha 256 _ _) as [[|] rem] eqn:k;[|discriminate].
  intro. apply syntactic. now apply core_alpha_sound in k.
Qed.

Lemma reverse_alpha t u :
  core_alpha_eq (body bit t) (body bit u)=core_alpha_eq (body bit u) (body bit t).
Proof.
  destruct (core_alpha_eq (body bit t) (body bit u)) eqn:l.
  - pose proof (@shortcut _ _ l). congruence.
  - destruct (core_alpha_eq (body bit u) (body bit t)) eqn:r;[|reflexivity].
    pose proof (@shortcut _ _ r). congruence.
Qed.

Lemma same_shape a b : classify bit a=classify bit b -> shape a=shape b.
Proof.
  revert b. induction a as [i|x ix y iy];intros [j|u v];cbn [classify shape];try discriminate.
  - reflexivity.
  - intro eq. injection eq as l r. now rewrite (ix _ l),(iy _ r).
Qed.

Lemma same_bill a b c d :
  classify bit a=classify bit c -> classify bit b=classify bit d ->
  AtomCompare.bill bit a b=AtomCompare.bill bit c d.
Proof.
  intros ac bd.
  assert (reading : forall f, (AtomCompare.bill bit a b <=? f)=(AtomCompare.bill bit c d <=? f)).
  { intro f. pose proof (AtomCompare.compare bit a b f empty_context) as l.
    rewrite (@AtomProof.paints bit _ _ ac),(@AtomProof.paints bit _ _ bd),AtomCompare.compare in l.
    destruct (AtomCompare.bill bit a b <=? f),(AtomCompare.bill bit c d <=? f);
      try reflexivity;discriminate. }
  apply Nat.le_antisymm;apply Nat.leb_le;[rewrite reading|rewrite <-reading];apply Nat.leb_refl.
Qed.

Lemma same_fallback a b :
  classify bit a=classify bit b -> fallback bit a=fallback bit b.
Proof.
  intro eq. unfold fallback. now rewrite (@same_shape _ _ eq),(@same_bill _ _ _ _ eq eq).
Qed.

Lemma retype t u a b :
  classify bit a=classify bit b -> price bit t u a=price bit t u b.
Proof.
  revert u a b. induction t as [i|x t ih|fn jf y jy];intros [j|z u|g v] a b eq;
    cbn [price];try (now rewrite (@same_fallback _ _ eq)).
  destruct a as [i|a c],b as [j|b d];try discriminate.
  - now rewrite (@same_fallback _ _ eq).
  - cbn [classify] in eq. injection eq as dom cod.
    now rewrite (@same_bill _ _ _ _ dom dom),(ih u c d cod).
Qed.

Theorem reverse_price t u a :
  price bit t u a=price bit u t a.
Proof.
  revert u a. induction t as [i|x t ih|fn jf y jy];intros [j|z u|g v] a;
    cbn [price];rewrite (reverse_alpha _ _);try reflexivity.
  destruct a;[reflexivity|]. now rewrite ih.
Qed.

End Labels.

Print Assumptions syntactic.
Print Assumptions shortcut.
Print Assumptions reverse_alpha.
Print Assumptions same_shape.
Print Assumptions same_bill.
Print Assumptions same_fallback.
Print Assumptions retype.
Print Assumptions reverse_price.
