(** Closing both input binders. The unmodified ordinary checker must
    validate the domains itself. An earlier decline would be consistent
    with a lower bound, so prove explicitly that the domains are checked
    and the precise result is eventually returned. *)
From LeanPort Require Import Syntax Checker VerifyExpr.
From Joint Require Import EquationsDecision EquationsSynthesis EquationsFast
  EquationsSpeed EquationsTower EquationsBatch EquationsRendering
  EquationsOrdinary EquationsGap EquationsThreshold Injectivity.
Import ListNotations Batch Ordinary Rendering FastInference Tower Threshold.
Set Implicit Arguments.
Unset Strict Implicit.

Module Closed.
Definition sample k := VLam (Tower.endo (term k)) (VLam (term k) Gap.call).
Definition output k := VForallE (Tower.endo (term k)) (VForallE (term k) (term k)).
Definition source k := render (sample k).
Definition expected k := render (output k).

Lemma fast_closed k : attempt 2 0 [] (sample k) = respond (output k).
Proof.
  pose proof (Gap.first_answer k) as h. unfold attempt in h. rewrite Gap.setup_checked in h.
  unfold attempt, sample, output. cbn [checkedInfer contextRun].
  unfold Gap.context in h. rewrite h.
  unfold checkedAsType in *. unfold Tower.endo, vlift. rewrite Gap.lift_term.
  cbn [checkedInfer]. rewrite !term_checked. reflexivity.
Qed.

Theorem translated k :
  VTrTyping [] venv_empty [] vl_empty (source k) (expected k) (sample k) (output k) /\
  VInferType venv_empty 0 vpat_empty [] (sample k) (output k).
Proof.
  pose proof (attempt_exact (fast_closed k)) as h.
  symmetry in h. apply synthesize_exact in h as [wg hs].
  exact (conj (print_typing wg (VInferType_hasType (PatternParamsFor_empty empty_injectivity) wg hs)) hs).
Qed.

Lemma source_shape k : source k = lam (Batch.endo (P k)) (lam (P k) Call).
Proof. unfold source, sample, Batch.endo, P, Tower.endo, vlift. cbn [render]. now rewrite lift_render. Qed.

Lemma expected_shape k :
  expected k = EPi NameAnon BDefault (Batch.endo (P k)) (EPi NameAnon BDefault (P k) (P k)).
Proof. unfold expected, output, Batch.endo, P, Tower.endo, vlift. cbn [render]. now rewrite lift_render. Qed.

Lemma checked_num k n g :
  infer_step (checker (S (S (S (S (S n))))) [] []) (S (S (S (S (S n))))) [] [] true g
    (render (num k)) = Accept poly.
Proof.
  induction k as [|k ih]; [reflexivity|].
  cbn [num render infer_step]. rewrite ih. destruct k as [|[|k]]; reflexivity.
Qed.

Lemma checked_P k n g :
  infer_step (checker (S (S (S (S (S n))))) [] []) (S (S (S (S (S n))))) [] [] true g
    (P k) = Accept X.
Proof.
  unfold P. cbn [term render infer_step]. rewrite checked_num. reflexivity.
Qed.

Lemma checked_endo k n g :
  infer_step (checker (S (S (S (S (S n))))) [] []) (S (S (S (S (S n))))) [] [] true g
    (Batch.endo (P k)) = Accept (ESort (LIMax (LSucc LZero) (LSucc LZero))).
Proof.
  unfold Batch.endo. rewrite lift_P. cbn [infer_step]. rewrite !checked_P. reflexivity.
Qed.

Lemma early_num k n g : n < 5 ->
  infer_step (checker n [] []) n [] [] true g (render (num (S k))) = Decline OutOfFuel.
Proof.
  destruct n as [|[|[|[|[|n]]]]]; intro h; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia].
Qed.

Lemma early_P k n g : n < 5 ->
  infer_step (checker n [] []) n [] [] true g (P (S k)) = Decline OutOfFuel.
Proof.
  intro h. unfold P. cbn [term render infer_step].
  rewrite (@early_num k n g h). reflexivity.
Qed.

Lemma early k n : n < 6 ->
  Checker.infer n [] [] empty_context (source (S k)) = Decline OutOfFuel.
Proof.
  destruct n as [|n]; [reflexivity|]. intro le. rewrite source_shape.
  change (infer_step (checker n [] []) n [] [] true empty_context
    (Batch.lam (Batch.endo (P (S k))) (Batch.lam (P (S k)) Call)) = Decline OutOfFuel).
  unfold Batch.lam, Batch.endo. cbn [infer_step]. rewrite (@early_P k n empty_context ltac:(lia)).
  reflexivity.
Qed.

Lemma late k n :
  Checker.infer (6+n) [] [] empty_context (source k) =
    bind (Checker.infer (6+n) [] [] (setup k) Call) (fun T =>
    Accept (EPi NameAnon BDefault (Batch.endo (P k))
      (EPi NameAnon BDefault (P k) T))).
Proof.
  rewrite source_shape. unfold Checker.infer.
  change (infer_step (checker (5+n) [] []) (5+n) [] [] true empty_context
    (Batch.lam (Batch.endo (P k)) (Batch.lam (P k) Call)) =
    bind (infer_step (checker (5+n) [] []) (5+n) [] [] true (setup k) Call)
      (fun T => Accept (EPi NameAnon BDefault (Batch.endo (P k)) (EPi NameAnon BDefault (P k) T)))).
  cbn [Batch.lam infer_step Nat.add]. rewrite checked_endo, checked_P. unfold setup.
  destruct (infer_step (checker (S (S (S (S (S n))))) [] []) (S (S (S (S (S n))))) [] [] true (push_binding (push_binding empty_context (Batch.endo (P k)) None) (P k) None) Call); reflexivity.
Qed.

Lemma tower_growth k : S k <= tower k.
Proof.
  induction k as [|k ih]; [reflexivity|].
  assert (h : forall n, S n <= 2 ^ n).
  { induction n; [reflexivity|]. cbn [Nat.pow]. lia. }
  change (S (S k) <= 2 ^ tower k). exact (Nat.le_trans _ _ _ (proj1 (Nat.succ_le_mono _ _) ih) (h _)).
Qed.

Theorem exact_closed k n :
  Checker.infer n [] [] empty_context (source (10+k)) =
    if beta (10+k) + 2 <? n then Accept (expected (10+k)) else Decline OutOfFuel.
Proof.
  destruct (Nat.lt_ge_cases n 6) as [small|large].
  - assert (t : Checker.infer n [] [] empty_context (source (10+k)) = Decline OutOfFuel) by exact (@early (9+k) n small). rewrite t. destruct (Nat.ltb_spec (beta (10+k)+2) n);
      [pose proof (beta_lower_bound (10+k)); pose proof (tower_growth (10+k)); lia|reflexivity].
  - replace n with (6+(n-6)) by lia.
    rewrite late, exact_infer, expected_shape.
    destruct (beta (10+k) + 2 <? 6 + (n-6)); reflexivity.
Qed.

Theorem closed_gap k :
  let h := 10+k in
  VTrTyping [] venv_empty [] vl_empty (source h) (expected h) (sample h) (output h) /\
  (forall n, n <= tower h + 2 ->
    Checker.infer n [] [] empty_context (source h) = Decline OutOfFuel) /\
  (forall n, beta h + 3 <= n ->
    Checker.infer n [] [] empty_context (source h) = Accept (expected h)) /\
  attempt 2 0 [] (sample h) = respond (output h).
Proof.
  intro h. split; [exact (proj1 (translated h))|].
  pose proof (beta_lower_bound h) as lb. split.
  - intros n le. unfold h in *. rewrite exact_closed.
    destruct (Nat.ltb_spec (beta (10+k)+2) n); [lia|reflexivity].
  - split; [|apply fast_closed]. intros n le. unfold h in *. rewrite exact_closed.
    destruct (Nat.ltb_spec (beta (10+k)+2) n); [reflexivity|lia].
Qed.

Theorem linear_size k :
  Squaring.nodes (sample k) = Squaring.nodes (sample 0) + 3 * S (Squaring.nodes power) * k.
Proof.
  pose proof (Gap.linear_size k) as h. unfold Gap.size in h.
  unfold sample. cbn [Squaring.nodes]. lia.
Qed.

Example fast_closed_20 : fast_synthesize 0 [] (sample 20) = Some (output 20).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions translated.
Print Assumptions exact_closed.
Print Assumptions closed_gap.
Print Assumptions linear_size.
Print Assumptions fast_closed_20.
End Closed.
