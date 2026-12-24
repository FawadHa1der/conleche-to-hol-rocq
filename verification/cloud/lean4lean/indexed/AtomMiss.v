(** A bare tagged fibre is already in weak-head form. Distinct
    tags need seven levels of conversion fuel. Comparing a product
    on the left still inspects its sort. *)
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

Lemma opposite g c d f :
  MotiveUnder.conv g f (tag_type c) (tag_type d) =
    if (if Bool.eqb c d then 1 else 7) <=? f
    then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof.
  destruct c,d;destruct f as [|[|[|[|[|[|[|n]]]]]]];reflexivity.
Qed.

Lemma head g b n : whnf_method (checker (S (S n)) ds []) g (tag_type b)
    = Accept (tag_type b).
Proof. destruct b;reflexivity. Qed.

Section Labels.
Variable bit : nat -> bool.

Lemma leaf_left g a b c f :
  MotiveUnder.conv g f (tag_type c) (paint bit (arr a b)) =
  if 3 <=? f then Accept false else Decline OutOfFuel.
Proof. destruct f as [|[|[|n]]];reflexivity. Qed.

Lemma tiny_miss g a b d :
  MotiveUnder.conv g 2 (paint bit (arr a b)) (tag_type d) = Decline OutOfFuel.
Proof.
  unfold MotiveUnder.conv. change 2 with (S 1). rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := paint bit (arr a b)). set (y := tag_type d).
  assert (q : core_quick rec 1 g x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds g x y = Accept false) by reflexivity.
  assert (i : infer_method rec g x = Decline OutOfFuel) by apply tiny.
  rewrite q,s. unfold core_proof_irrel. now rewrite i.
Qed.

Lemma leaf_right g a b d f :
  MotiveUnder.conv g f (paint bit (arr a b)) (tag_type d) =
  if 3 + right_depth (shape b) <=? f then Accept false else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|n]]];[reflexivity|reflexivity|apply tiny_miss|].
  change (S (S (S n))) with (S (2+n)).
  unfold MotiveUnder.conv. rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := paint bit (arr a b)). set (y := tag_type d).
  set (t := fork (shape a) (shape b)).
  assert (q : core_quick rec (2+n) g x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds g x y = Accept false) by reflexivity.
  assert (i : infer_method rec g x = Accept (ESort (univ t))) by apply sorted.
  assert (z : sort_of rec g (ESort (univ t)) = Accept (LSucc (univ t))) by apply ShapeCrossMiss.sort_probe.
  assert (w : whnf_method rec g (ESort (univ t)) = Accept (ESort (univ t)))
    by exact (@ShapeCrossMiss.whnf_sort n g _ (ShapeFrontSort.checked t)).
  rewrite q,s. unfold core_proof_irrel. rewrite i. cbn [Syntax.bind].
  rewrite z. cbn [Syntax.bind].
  pose proof (ShapeCrossMiss.higher (shape a) (shape b) (2+n)) as u. fold t in u. rewrite u.
  change (3 + right_depth (shape b) <=? S (2+n)) with (S (S (right_depth (shape b))) <=? 2+n).
  destruct (S (S (right_depth (shape b))) <=? 2+n);[|reflexivity].
  change (compare_after_whnf rec (2+n) ds g x y = Accept false).
  unfold compare_after_whnf. assert (e : core_alpha_eq x y = false) by reflexivity. rewrite e.
  change ((a <- infer_method rec g x ;; z' <- sort_of rec g a ;;
    p <- level_equiv (2+n) z' LZero ;;
    if p then (b <- infer_method rec g y ;; defeq_method rec g a b)
    else core_compare_fallback rec (2+n) ds g x y) = Accept false).
  rewrite i. cbn [Syntax.bind]. rewrite z. cbn [Syntax.bind]. rewrite u.
  change (core_unit_like rec ds g x y = Accept false).
  unfold core_unit_like. rewrite i. cbn [Syntax.bind]. now rewrite w.
Qed.

End Labels.

Print Assumptions opposite.
Print Assumptions head.
Print Assumptions leaf_left.
Print Assumptions tiny_miss.
Print Assumptions leaf_right.
