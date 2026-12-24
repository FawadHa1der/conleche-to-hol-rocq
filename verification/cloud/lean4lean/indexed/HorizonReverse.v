(** A product on the left requires the full right depth test before the mismatch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows AtomView AtomCost AtomAdmit.
From Joint Require LimitDecl LimitGate CrossBase ShapeCompare ShapeFrontSort
  ShapeCrossMiss MotiveUnder AtomCompare AtomMiss AtomInfer AtomCheck
  AtomBridge AtomProof AtomCongruence AtomEquality AtomPrice AtomRaw AtomDecision.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require HorizonBase HorizonLazy.
From Joint Require HorizonTag.

Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.

Lemma sort_probe g t n :
  sort_of (inference_only (checker (2+n) e [])) g (ESort (univ t)) =
    Accept (LSucc (univ t)).
Proof.
  set (rec := inference_only _). unfold sort_of.
  assert (i : infer_method rec g (ESort (univ t)) = Accept (ESort (LSucc (univ t)))).
  { change (Syntax.bind (check_level [] (univ t)) (fun _ => Accept (ESort (LSucc (univ t)))) =
      Accept (ESort (LSucc (univ t)))).
    now rewrite ShapeFrontSort.checked. }
  rewrite i. cbn [Syntax.bind].
  assert (w : whnf_method rec g (ESort (LSucc (univ t))) = Accept (ESort (LSucc (univ t))))
    by (unfold rec;rewrite ShapeCrossMiss.strip;change (2+n) with (S (S n));apply CrossBase.whnf_sort,ShapeFrontSort.checked).
  now rewrite w.
Qed.

Variable bit : nat -> bool.

Lemma tiny_miss g a b d :
  HorizonTag.conv e g 2 (paint bit (arr a b)) (tag_type d) = Decline OutOfFuel.
Proof.
  unfold HorizonTag.conv. change 2 with (S 1). rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := paint bit (arr a b)). set (y := tag_type d).
  assert (q : core_quick rec 1 g x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec e g x y = Accept false) by reflexivity.
  assert (i : infer_method rec g x = Decline OutOfFuel) by exact (@HorizonBase.starved e live bit (arr a b) g false).
  rewrite q,s. unfold core_proof_irrel. now rewrite i.
Qed.

Lemma leaf_right g a b d f :
  HorizonTag.conv e g f (paint bit (arr a b)) (tag_type d) =
  if 3 + right_depth (shape b) <=? f then Accept false else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|n]]];[reflexivity|reflexivity|apply tiny_miss|].
  change (S (S (S n))) with (S (2+n)).
  unfold HorizonTag.conv. rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := paint bit (arr a b)). set (y := tag_type d).
  set (t := fork (shape a) (shape b)).
  assert (q : core_quick rec (2+n) g x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec e g x y = Accept false) by reflexivity.
  assert (i : infer_method rec g x = Accept (ESort (univ t))) by exact (@HorizonBase.sorted e live bit (arr a b) n false g).
  assert (z : sort_of rec g (ESort (univ t)) = Accept (LSucc (univ t))) by apply sort_probe.
  assert (w : whnf_method rec g (ESort (univ t)) = Accept (ESort (univ t)))
    by (unfold rec;rewrite ShapeCrossMiss.strip;change (2+n) with (S (S n));apply CrossBase.whnf_sort,ShapeFrontSort.checked).
  rewrite q,s. unfold core_proof_irrel. rewrite i. cbn [Syntax.bind].
  rewrite z. cbn [Syntax.bind].
  pose proof (ShapeCrossMiss.higher (shape a) (shape b) (2+n)) as u. fold t in u. rewrite u.
  change (3 + right_depth (shape b) <=? S (2+n)) with (S (S (right_depth (shape b))) <=? 2+n).
  destruct (S (S (right_depth (shape b))) <=? 2+n);[|reflexivity].
  assert (wx : whnf_core_method rec true g x = Accept x) by reflexivity.
  assert (wy : whnf_core_method rec true g y = Accept y)
     by exact (@HorizonBase.tag_core e live n true g d).
  rewrite wx,wy. cbn [Syntax.bind].
  assert (pair : HorizonLazy.pair x y) by constructor.
  rewrite (@HorizonLazy.stuck e live rec g x y (2+n) (2+n) pair).
  change (compare_after_whnf rec (2+n) e g x y = Accept false).
  unfold compare_after_whnf. assert (miss : core_alpha_eq x y = false) by reflexivity. rewrite miss.
  change ((a <- infer_method rec g x ;; z' <- sort_of rec g a ;;
    p <- level_equiv (2+n) z' LZero ;;
    if p then (b <- infer_method rec g y ;; defeq_method rec g a b)
    else core_compare_fallback rec (2+n) e g x y) = Accept false).
  rewrite i. cbn [Syntax.bind]. rewrite z. cbn [Syntax.bind]. rewrite u.
  unfold core_compare_fallback. unfold y. rewrite HorizonLazy.eta by exact live.
  change (core_unit_like rec e g x y = Accept false).
  unfold core_unit_like. rewrite i. cbn [Syntax.bind]. now rewrite w.
Qed.

End Transport.

Print Assumptions sort_probe.
Print Assumptions tiny_miss.
Print Assumptions leaf_right.
