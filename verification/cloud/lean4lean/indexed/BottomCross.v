(** Comparing Prop with an annotation is asymmetric. These are the
    two cross cases needed both by Pi conversion and application. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import ShapeBase ArrowReader DLeafSimple DLeafAlgebra Arrows BottomWorld.
From Joint Require AtomView CrossBase AtomProof DLeafDecide BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomView.
From Joint Require ShapeCrossMiss.

Section Ambient.
Variable e : environment.
Definition conv g f := defeq_method (checker f e []) g.

Lemma stuck_left rec g a n k :
  core_lazy_delta (S k) rec n e [] g (ESort LZero) (paint a)=
  Accept (ConversionStuck (ESort LZero) (paint a)).
Proof.
  destruct a;cbn [paint bottom core_lazy_delta];unfold core_offset;
    destruct (core_nat_ready e);reflexivity.
Qed.

Lemma stuck_right rec g a n k :
  core_lazy_delta (S k) rec n e [] g (paint a) (ESort LZero)=
  Accept (ConversionStuck (paint a) (ESort LZero)).
Proof.
  destruct a;cbn [paint bottom core_lazy_delta];unfold core_offset;
    destruct (core_nat_ready e);reflexivity.
Qed.

Lemma left g a f : conv g f (ESort LZero) (paint a) =
  if 4 <=? f then Accept false else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|[|n]]]];try (destruct a;reflexivity).
  unfold conv. rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  set (rec:=inference_only _).
  pose proof (stuck_left rec g a (3+n) (3+n)) as stall.
  destruct a;match type of stall with ?lhs = _ => change ((p <- lhs ;;
       match p with
       | ConversionDone ok => Accept ok
       | ConversionStuck x y => core_finish_conversion rec (3+n) e [] g x y
       end) = Accept false) end;now rewrite stall.
Qed.

Lemma sort_probe g t n :
  sort_of (inference_only (checker (2+n) e [])) g (ESort (BottomLevel.rank t)) =
    Accept (LSucc (BottomLevel.rank t)).
Proof.
  set (rec := inference_only _). unfold sort_of.
  assert (i : infer_method rec g (ESort (BottomLevel.rank t)) = Accept (ESort (LSucc (BottomLevel.rank t)))).
  { change (Syntax.bind (check_level [] (BottomLevel.rank t)) (fun _ => Accept (ESort (LSucc (BottomLevel.rank t)))) =
      Accept (ESort (LSucc (BottomLevel.rank t)))).
    now rewrite BottomLevel.checked. }
  rewrite i. cbn [Syntax.bind].
  assert (w : whnf_method rec g (ESort (LSucc (BottomLevel.rank t))) = Accept (ESort (LSucc (BottomLevel.rank t))))
    by (unfold rec;rewrite ShapeCrossMiss.strip;change (2+n) with (S (S n));apply CrossBase.whnf_sort,BottomLevel.checked).
  now rewrite w.
Qed.



Lemma tiny_miss g a :
  conv g 2 (paint a) (ESort LZero) = Decline OutOfFuel.
Proof.
  unfold conv. change 2 with (S 1). rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := paint a). set (y := ESort LZero).
  assert (q : core_quick rec 1 g x y = Accept None) by (unfold x;destruct a;reflexivity).
  assert (s : core_true_shortcut rec e g x y = Accept false) by (unfold x;destruct a;reflexivity).
  assert (i : infer_method rec g x = Decline OutOfFuel) by exact (@starved e a false g).
  rewrite q,s. unfold core_proof_irrel. now rewrite i.
Qed.

Lemma right g a f :
  conv g f (paint a) (ESort LZero) =
  if 3 + right_depth (AtomView.shape a) <=? f then Accept false else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|n]]];[reflexivity|destruct a;reflexivity|apply tiny_miss|].
  change (S (S (S n))) with (S (2+n)).
  unfold conv. rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := paint a). set (y := ESort LZero).

  assert (q : core_quick rec (2+n) g x y = Accept None) by (unfold x;destruct a;reflexivity).
  assert (s : core_true_shortcut rec e g x y = Accept false) by (unfold x;destruct a;reflexivity).
  assert (i : infer_method rec g x = Accept (ESort (BottomLevel.rank a))) by exact (@sorted e a n false g).
  assert (z : sort_of rec g (ESort (BottomLevel.rank a)) = Accept (LSucc (BottomLevel.rank a))) by apply sort_probe.
  assert (w : whnf_method rec g (ESort (BottomLevel.rank a)) = Accept (ESort (BottomLevel.rank a)))
    by (unfold rec;rewrite ShapeCrossMiss.strip;change (2+n) with (S (S n));apply CrossBase.whnf_sort,BottomLevel.checked).
  rewrite q,s. unfold core_proof_irrel. rewrite i. cbn [Syntax.bind].
  rewrite z. cbn [Syntax.bind].
  pose proof (BottomLevel.higher a (2+n)) as u. rewrite u.
  change (3 + right_depth (AtomView.shape a) <=? S (2+n)) with (2+right_depth (AtomView.shape a) <=? 2+n).
  destruct (2+right_depth (AtomView.shape a) <=? 2+n) eqn:ok;[|reflexivity].
  assert (wx : whnf_core_method rec true g x = Accept x) by (unfold x;destruct a;reflexivity).
  assert (wy : whnf_core_method rec true g y = Accept y)
     by reflexivity.
  rewrite wx,wy. cbn [Syntax.bind].
  pose proof (@stuck_right rec g a (2+n) (2+n)) as stall. fold x y in stall. rewrite stall.
  assert (final : (a <- infer_method rec g x ;; z' <- sort_of rec g a ;;
    p <- level_equiv (2+n) z' LZero ;;
    if p then (b <- infer_method rec g y ;; defeq_method rec g a b)
    else core_unit_like rec e g x y) = Accept false).
  { rewrite i. cbn [Syntax.bind]. rewrite z. cbn [Syntax.bind]. rewrite u.
    cbn [Syntax.bind]. unfold core_unit_like. rewrite i. cbn [Syntax.bind]. now rewrite w. }
  unfold x in *. destruct a;exact final.
Qed.

End Ambient.

Print Assumptions left.
Print Assumptions sort_probe.
Print Assumptions tiny_miss.
Print Assumptions right.
