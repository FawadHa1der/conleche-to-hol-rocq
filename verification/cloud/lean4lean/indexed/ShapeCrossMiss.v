(** A mismatch between a fibre and a product stops before traversing
    either tree, but the proof test still inspects the first sort. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations.
From Joint Require Import LimitDecl LimitGate BodyChecks TwinStep SwitchKey
  SyncSample ShapeBase.
From Joint Require CrossBase MotiveUnder ShapeCompare ShapeLevel ShapeFrontSort.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma leaf_left g a b k c d f :
  MotiveUnder.conv g f (at_index leaf k c) (at_tag (fork a b) d) =
  if 3 <=? f then Accept false else Decline OutOfFuel.
Proof. destruct f as [|[|[|n]]];reflexivity. Qed.

Lemma sorted t n g k c p :
  ShapeFrontSort.step n false g (ty t (fun _ => fibre (index k c)) p) =
    Accept (ESort (univ t)).
Proof.
  revert g p. induction t as [|a ia b ib];intros g p;[reflexivity|].
  unfold ShapeFrontSort.step in *. cbn [ty infer_step univ].
  rewrite ia. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked. cbn [Syntax.bind].
  rewrite ib. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked. reflexivity.
Qed.

Lemma tiny t g k c p :
  infer_step (checker 0 ds []) 0 ds [] false g (ty t (fun _ => fibre (index k c)) p) =
    Decline OutOfFuel.
Proof. induction t;[reflexivity|]. cbn [ty infer_step]. now rewrite IHt1. Qed.

Lemma higher a b f :
  level_equiv f (LSucc (univ (fork a b))) LZero =
    if S (S (right_depth b)) <=? f then Accept false else Decline OutOfFuel.
Proof.
  unfold level_equiv,normalize_level. cbn [level_has_meta]. rewrite ShapeLevel.clean.
  destruct f as [|f];[reflexivity|]. cbn [normalize_aux univ]. rewrite ShapeLevel.expand.
  change (S (S (right_depth b)) <=? S f) with (S (right_depth b) <=? f).
  destruct (S (right_depth b) <=? f);[|reflexivity].
  assert (pos : 2^right_depth b <> 0) by (apply Nat.pow_nonzero;lia).
  unfold ShapeLevel.copies. destruct (2^right_depth b) as [|n];[contradiction|reflexivity].
Qed.

Lemma strip rec g x :
  whnf_method (inference_only rec) g x = whnf_method rec g x.
Proof. reflexivity. Qed.

Lemma whnf_sort n g u : check_level [] u = Accept tt ->
  whnf_method (inference_only (checker (2+n) ds [])) g (ESort u) = Accept (ESort u).
Proof.
  rewrite strip. change (2+n) with (S (S n)).
  exact (@CrossBase.whnf_sort (S n) ds [] g u).
Qed.

Lemma sort_probe g t n :
  sort_of (inference_only (checker (2+n) ds [])) g (ESort (univ t)) =
    Accept (LSucc (univ t)).
Proof.
  set (rec := inference_only _). unfold sort_of.
  assert (i : infer_method rec g (ESort (univ t)) = Accept (ESort (LSucc (univ t)))).
  { change (Syntax.bind (check_level [] (univ t)) (fun _ => Accept (ESort (LSucc (univ t)))) =
      Accept (ESort (LSucc (univ t)))).
    now rewrite ShapeFrontSort.checked. }
  rewrite i. cbn [Syntax.bind].
  assert (w : whnf_method rec g (ESort (LSucc (univ t))) = Accept (ESort (LSucc (univ t))))
    by exact (@whnf_sort n g (LSucc (univ t)) (ShapeFrontSort.checked t)).
  now rewrite w.
Qed.

Lemma tiny_miss g a b k c d :
  MotiveUnder.conv g 2 (at_index (fork a b) k c) (at_tag leaf d) = Decline OutOfFuel.
Proof.
  unfold MotiveUnder.conv. change 2 with (S 1). rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := at_index _ _ _). set (y := at_tag _ _).
  assert (q : core_quick rec 1 g x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds g x y = Accept false) by reflexivity.
  assert (i : infer_method rec g x = Decline OutOfFuel) by apply tiny.
  rewrite q,s. unfold core_proof_irrel. now rewrite i.
Qed.

Lemma leaf_right g a b k c d f :
  MotiveUnder.conv g f (at_index (fork a b) k c) (at_tag leaf d) =
  if 3 + right_depth b <=? f then Accept false else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|n]]];[reflexivity|reflexivity|apply tiny_miss|].
  change (S (S (S n))) with (S (2+n)).
  unfold MotiveUnder.conv. rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := at_index _ _ _). set (y := at_tag _ _).
  set (t := fork a b).
  assert (q : core_quick rec (2+n) g x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds g x y = Accept false) by reflexivity.
  assert (i : infer_method rec g x = Accept (ESort (univ t))) by apply sorted.
  assert (z : sort_of rec g (ESort (univ t)) = Accept (LSucc (univ t))) by apply sort_probe.
  assert (w : whnf_method rec g (ESort (univ t)) = Accept (ESort (univ t)))
    by exact (@whnf_sort n g _ (ShapeFrontSort.checked t)).
  rewrite q,s. unfold core_proof_irrel. rewrite i. cbn [Syntax.bind].
  rewrite z. cbn [Syntax.bind].
  pose proof (higher a b (2+n)) as u. fold t in u. rewrite u.
  change (3 + right_depth b <=? S (2+n)) with (S (S (right_depth b)) <=? 2+n).
  destruct (S (S (right_depth b)) <=? 2+n);[|reflexivity].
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

Print Assumptions leaf_left.
Print Assumptions sorted.
Print Assumptions tiny.
Print Assumptions higher.
Print Assumptions strip.
Print Assumptions whnf_sort.
Print Assumptions sort_probe.
Print Assumptions tiny_miss.
Print Assumptions leaf_right.
