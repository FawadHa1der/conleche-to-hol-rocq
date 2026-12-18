(** The public infer entry point in the pinned ordinary checker.
    The argument and expected type are literally identical. The
    checker's 256-node alpha probe exhausts its budget on these inputs,
    then conversion enters its actual batched weak-head evaluator. *)
From LeanPort Require Import Syntax Checker Universes EagerPolicy.
From Joint Require Import EquationsDecision EquationsSynthesis EquationsFast
  EquationsSpeed EquationsTower EquationsBatch.
Import ListNotations Batch.
Set Implicit Arguments.
Unset Strict Implicit.

Module Ordinary.
Definition P k := render (Tower.term k).
Definition X := render Squaring.ty.
Definition Z := render Squaring.prop.
Definition poly := render Tower.numeral.
Definition id := render Squaring.ident.
Definition Call := EApp (EBVar 1) (EBVar 0).
Definition setup k := push_binding (push_binding empty_context (endo (P k)) None) (P k) None.

Lemma lift_render n i x : lift n i (render x) = render (vliftN n i x).
Proof.
  revert i. induction x; intro j; cbn [render lift vliftN]; try reflexivity.
  - unfold vliftVar. destruct (Nat.leb_spec j n0), (Nat.ltb_spec n0 j); try lia; reflexivity.
  - now rewrite IHx1, IHx2.
  - now rewrite IHx1, IHx2.
  - now rewrite IHx1, IHx2.
Qed.

Lemma lift_P n i k : lift n i (P k) = P k.
Proof.
  unfold P. rewrite lift_render.
  now rewrite (@vclosedN_vliftN_eq _ _ _ (@vclosedN_mono _ 0 i ltac:(lia) (Tower.closed_term k))).
Qed.

Lemma lift_endo n i k : lift n i (endo (P k)) = endo (P k).
Proof. unfold endo. cbn [lift]. now rewrite !lift_P. Qed.

Lemma alpha_exhausted k : core_alpha_eq (P (10 + k)) (P (10 + k)) = false.
Proof. reflexivity. Qed.

Lemma whnf_pi n g A B :
  whnf_method (checker (S n) [] []) g (EPi NameAnon BDefault A B) =
  Accept (EPi NameAnon BDefault A B).
Proof. reflexivity. Qed.

Lemma infer_cheap k n g :
  infer_step (checker (S n) [] []) (S n) [] [] false g (render (Tower.num k)) = Accept poly.
Proof. destruct k; reflexivity. Qed.

Lemma infer_P k n g :
  infer_step (checker (S n) [] []) (S n) [] [] false g (P k) = Accept X.
Proof.
  unfold P. cbn [Tower.term render infer_step].
  rewrite infer_cheap. reflexivity.
Qed.

Lemma cheap_declines k g :
  infer_step (checker 0 [] []) 0 [] [] false g (P k) = Decline OutOfFuel.
Proof. destruct k; reflexivity. Qed.

Lemma proof_check k g n :
  core_proof_irrel (inference_only (checker n [] [])) n g (P k) (P k) =
    match n with
    | 0 | 1 | 2 => Decline OutOfFuel
    | S (S (S _)) => Accept None
    end.
Proof.
  destruct n as [|[|n]]; [reflexivity|destruct k; reflexivity|].
  unfold core_proof_irrel.
  assert (test : infer_method (inference_only (checker (S (S n)) [] [])) g (P k) = Accept X) by (apply infer_P).
  rewrite test. destruct n; reflexivity.
Qed.

Lemma defeq_lower_bound k g n : core_alpha_eq (P k) (P k) = false ->
  n <= Tower.tower k ->
  defeq_method (checker (S n) [] []) g (P k) (P k) = Decline OutOfFuel.
Proof.
  intros miss le.
  change (defeq_step (checker n [] []) n [] [] g (P k) (P k) = Decline OutOfFuel).
  unfold defeq_step, core_quick. rewrite miss.
  assert (step : whnf_core_method (inference_only (checker n [] [])) true g (P k) = Decline OutOfFuel).
  { exact (@checker_whnf_lower_bound k g n le). }
  rewrite proof_check, step. destruct n as [|[|[|n]]]; reflexivity.
Qed.

Theorem infer_lower_bound k n : core_alpha_eq (P k) (P k) = false ->
  n <= Tower.tower k + 2 ->
  Checker.infer n [] [] (setup k) Call = Decline OutOfFuel.
Proof.
  intros miss le. destruct n as [|[|n]]; [reflexivity| |].
  - unfold Checker.infer, Call, setup.
    cbn [checker checker_mode infer_method infer_step push_binding
      bound_context nth_error binding_type bind whnf_method]. reflexivity.
  - change (infer_step (checker (S n) [] []) (S n) [] [] true (setup k) Call =
      Decline OutOfFuel).
    unfold Call, setup. cbn [infer_step push_binding bound_context nth_error binding_type bind].
    rewrite lift_endo, lift_P. unfold endo. rewrite whnf_pi.
    cbn [bind]. unfold application_type_defeq. cbn [is_eager_reduce_argument].
    rewrite (@defeq_lower_bound k _ n miss ltac:(lia)). reflexivity.
Qed.

Theorem large_infer_lower_bound k n :
  n <= Tower.tower (10 + k) + 2 ->
  Checker.infer n [] [] (setup (10+k)) Call = Decline OutOfFuel.
Proof. exact (@infer_lower_bound (10+k) n (alpha_exhausted k)). Qed.
End Ordinary.
Print Assumptions Ordinary.proof_check.
Print Assumptions Ordinary.defeq_lower_bound.
Print Assumptions Ordinary.large_infer_lower_bound.
