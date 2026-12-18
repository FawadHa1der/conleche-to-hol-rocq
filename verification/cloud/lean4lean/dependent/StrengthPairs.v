(** Construction of conversion trees by well-founded descent on the
    sum of the two bounds. Spine decomposition never asks for equality
    to be stripped out of a weakening before descending. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From Joint Require Import NestNeutral NestSpine StratChain StratEndpoints
  PointSort SubjectHeads SubjectSpine StrengthNorm StrengthNormLemmas
  StrengthBounds StrengthCompare StrengthSteps.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Definition Smaller (k : nat) := forall U G x y d e,
  d + e < k -> VCtxWF E U G -> VIsDefEqU E U G x y ->
  Bound U G x d -> Bound U G y e -> Compare U G x y.

Section Step.
Context {k : nat} (ih : Smaller k).

Lemma step_spine {U G x y i j} :
  VCtxWF E U G -> 2*i + 2*j < k ->
  SpineEq U G x y -> NormNeutral U G x i -> NormNeutral U G y j ->
  CompareNeutral U G x y.
Proof.
  intros wg bound eq. induction eq as [a|f g a b sp isp arg]; intros nx ny.
  - apply c_var.
  - inversion nx; subst. inversion ny; subst.
    apply c_app; [now apply isp|].
    apply (@ih U G a b _ _ bound wg arg); now apply b_norm.
Qed.

Lemma step_neutral {U G x y i j} :
  ContextSpineInversion ->
  VCtxWF E U G -> VIsDefEqU E U G x y ->
  NormNeutral U G x i -> NormNeutral U G y j ->
  ((exists a, x = VBVar a) \/ 2*i + 2*j < k) ->
  Compare U G x y.
Proof.
  intros inv wg eq nx ny le.
  destruct (compare_spine_or_proof inv wg eq (norm_neutral nx) (norm_neutral ny))
    as [done|[D [wd spine]]]; [exact done|].
  eapply c_ctx; [exact wd|].
  destruct le as [[a ->]|lt].
  - cbn [vliftN] in *. inversion spine; subst. apply c_var.
  - apply (step_spine wd lt spine).
    + exact (norm_neu_weak nx (VCtxLiftN_zero D G eq_refl)).
    + exact (norm_neu_weak ny (VCtxLiftN_zero D G eq_refl)).
Qed.

Context (pi : SortedPiCancellation E).

Lemma step_product {U G A B C D d e} :
  d + e <= k -> VCtxWF E U G ->
  VIsDefEqU E U G (VForallE A B) (VForallE C D) ->
  Inspect U G (VForallE A B) d -> Inspect U G (VForallE C D) e ->
  Compare U G (VForallE A B) (VForallE C D).
Proof.
  intros le wg eq left right.
  destruct (inspect_pi left) as [i [-> [na nb]]].
  destruct (inspect_pi right) as [j [-> [nc nd]]].
  destruct (compare_products pi wg eq) as [[u dom] [v body]].
  pose proof (strat_cons wg (VIsDefEq_refl_l dom)) as wa.
  pose proof (norm_cast (VDF_symm dom) nd) as nd'.
  assert (bound : 2*i + 2*j < k) by lia.
  assert (ac : VIsDefEqU E U G A C) by (eexists; exact dom).
  assert (bd : VIsDefEqU E U (A :: G) B D) by (eexists; exact body).
  exact (c_pi ac bd (@ih _ _ _ _ _ _ bound wg ac (b_norm na) (b_norm nc))
    (@ih _ _ _ _ _ _ bound wa bd (b_norm nb) (b_norm nd'))).
Qed.

Lemma step_lambda {U G A B C D i j} :
  2*S i + 2*S j <= k -> VCtxWF E U G ->
  VIsDefEqU E U G (VLam A B) (VLam C D) ->
  Norm U G A i -> Norm U (A :: G) B i ->
  Norm U G C j -> Norm U (C :: G) D j ->
  Compare U G (VLam A B) (VLam C D).
Proof.
  intros le wg eq na nb nc nd.
  destruct (lambda_components pi wg eq) as [[u dom] body].
  pose proof (strat_cons wg (VIsDefEq_refl_l dom)) as wa.
  pose proof (norm_cast (VDF_symm dom) nd) as nd'.
  assert (bound : 2*i + 2*j < k) by lia.
  assert (ac : VIsDefEqU E U G A C) by (eexists; exact dom).
  exact (c_lam (@ih _ _ _ _ _ _ bound wg ac (b_norm na) (b_norm nc))
    (@ih _ _ _ _ _ _ bound wa body (b_norm nb) (b_norm nd'))).
Qed.

Lemma step_eta_l {U G A b y i j} :
  2*S i + 2*j <= k -> VCtxWF E U G -> VIsDefEqU E U G (VLam A b) y ->
  Norm U (A :: G) b i -> NormNeutral U G y j ->
  Compare U G (VLam A b) y.
Proof.
  intros le wg eq nb ny. destruct (lambda_against pi wg eq) as [wa body].
  apply c_eta_l. exact (@ih _ _ _ _ (2*i) (2*j+1) ltac:(lia) wa body
    (b_norm nb) (bound_fresh A ny)).
Qed.

Lemma step_eta_r {U G x A b i j} :
  2*i + 2*S j <= k -> VCtxWF E U G -> VIsDefEqU E U G x (VLam A b) ->
  NormNeutral U G x i -> Norm U (A :: G) b j ->
  Compare U G x (VLam A b).
Proof.
  intros le wg eq nx nb.
  destruct (lambda_against pi wg (VIsDefEqU_symm eq)) as [wa body].
  apply c_eta_r. exact (@ih _ _ _ _ (2*i+1) (2*j) ltac:(lia) wa
    (VIsDefEqU_symm body) (bound_fresh A nx) (b_norm nb)).
Qed.
End Step.

Lemma inspected_sort {U G x u e} :
  VCtxWF E U G -> VIsDefEqU E U G x (VSort u) -> Inspect U G x e ->
  exists v, x = VSort v /\ vlevel_equiv v u.
Proof.
  intros wg eq h. destruct (subject_sort wg eq) as [v [red lev]].
  exists v. exact (conj (VWHNF_whRedS (inspect_wh h) red) lev).
Qed.

Lemma inspected_pi {U G x A B e} :
  VCtxWF E U G -> VIsDefEqU E U G x (VForallE A B) -> Inspect U G x e ->
  exists C D, x = VForallE C D.
Proof.
  intros wg eq h. destruct (subject_pi wg eq) as [C [D red]].
  exists C,D. exact (VWHNF_whRedS (inspect_wh h) red).
Qed.

Lemma step_heads {k : nat} (ih : Smaller k)
  (pi : SortedPiCancellation E) (spine : ContextSpineInversion)
  {U G x y d e} :
  d + e <= k -> VCtxWF E U G -> VIsDefEqU E U G x y ->
  Inspect U G x d -> Inspect U G y e -> Compare U G x y.
Proof.
  intros le wg eq left right.
  pose proof left as l. pose proof right as r.
  destruct left as [u d|A B i na nb|A b i na nb|x i d nx di vi].
  - destruct (inspected_sort wg (VIsDefEqU_symm eq) r) as [v [-> lev]].
    apply c_sort. exact (vlevel_equiv_symm lev).
  - destruct (inspected_pi wg (VIsDefEqU_symm eq) r) as [C [D ->]].
    exact (step_product ih pi le wg eq l r).
  - destruct right as [v e|C D j nc nd|C b' j nc nd|y j e ny ej vj].
    + destruct (inspected_sort wg eq l) as [w [bad _]]. discriminate.
    + destruct (inspected_pi wg eq l) as [X [Y bad]]. discriminate.
    + exact (step_lambda ih pi le wg eq na nb nc nd).
    + exact (step_eta_l (i := i) (j := j) ih pi ltac:(lia) wg eq nb ny).
  - destruct right as [v e|C D j nc nd|C b' j nc nd|y j e ny ej vj].
    + destruct (inspected_sort wg eq l) as [w [-> _]]. inversion nx.
    + destruct (inspected_pi wg eq l) as [X [Y ->]]. inversion nx.
    + exact (step_eta_r (i := i) (j := j) ih pi ltac:(lia) wg eq nx nd).
    + apply (step_neutral ih spine wg eq nx ny).
      destruct vi; [now left|right;lia].
Qed.

Theorem compare_bound (pi : SortedPiCancellation E) (spine : ContextSpineInversion)
  {U G x y d e} :
  VCtxWF E U G -> VIsDefEqU E U G x y -> Bound U G x d -> Bound U G y e ->
  Compare U G x y.
Proof.
  assert (all : forall k, Smaller k).
  { intro k. induction k as [|k ih].
    - intros U0 G0 x0 y0 d0 e0 bad. lia.
    - intros U0 G0 x0 y0 d0 e0 lt wg eq bx by_.
      destruct (inspect_bound bx) as [[P [tp tx]]|[p [rx vx]]].
      + exact (compare_proof_l pi wg eq tp tx).
      + destruct (inspect_bound by_) as [[Q [tq ty]]|[q [ry vy]]].
        * exact (compare_proof_r pi wg eq tq ty).
        * apply (c_wh rx ry).
          exact (step_heads (d := d0) (e := e0) ih pi spine ltac:(lia) wg (compare_reduced pi wg eq rx ry) vx vy). }
  exact (@all (S (d+e)) U G x y d e (Nat.lt_succ_diag_r _)).
Qed.

Theorem compare_exists :
  SortedPiCancellation E -> ContextSpineInversion -> FiniteNormalization ->
  forall U G x y, VCtxWF E U G -> VIsDefEqU E U G x y -> Compare U G x y.
Proof.
  intros pi spine normal U G x y wg [T h].
  destruct (normal U G x wg (ex_intro _ T (VIsDefEq_refl_l h))) as [d nx].
  destruct (normal U G y wg (ex_intro _ T (VIsDefEq_refl_r h))) as [e ny].
  exact (compare_bound pi spine wg (ex_intro _ T h) (b_norm nx) (b_norm ny)).
Qed.

Print Assumptions step_heads.
Print Assumptions compare_bound.
Print Assumptions compare_exists.
