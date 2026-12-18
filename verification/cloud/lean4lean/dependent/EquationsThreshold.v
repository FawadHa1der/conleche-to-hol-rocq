(** Exact acceptance threshold for the original ordinary checker.
    To count its batched beta calls rather than individual contractions,
    add a cost action to the relation in EquationsBatch. At function
    types the extra cost is charged when the function is applied. *)
From LeanPort Require Import Syntax Checker EagerPolicy VerifyExpr.
From Joint Require Import EquationsDecision EquationsSpeed EquationsTower
  EquationsBatch EquationsOrdinary.
Import ListNotations Batch Ordinary.
Set Implicit Arguments.
Unset Strict Implicit.

Module Threshold.
Definition delay {A : Type} (d : A -> A) (f : A -> A) := fun x => d (f x).
Definition double {A : Type} (d : A -> A) (f : A -> A) := fun x => d (f (f x)).

Fixpoint count (k : nat) : forall A : Type, (A -> A) -> (A -> A) -> A -> A :=
  match k with
  | 0 => fun _ d f x => d (f x)
  | S j => fun A d f x => d (@count j (A -> A) (delay d) (double d) f x)
  end.

Definition Charged {A} (R : expr -> A -> Prop) d :=
  forall X b args out a, saturated (lam X b) args out ->
  R out a -> R (core_apps (lam X b) args) (d a).

Lemma charged_end {A} {R : expr -> A -> Prop} {d} :
  Charged R d -> Charged (EndRel R) (delay d).
Proof.
  intros charge X b args out F [nonempty beta] rep x a rx.
  change (R (core_apps (core_apps (lam X b) args) [x]) (d (F a))).
  rewrite <- (core_apps_app (lam X b) args [x]).
  apply (charge _ _ _ (EApp out x)).
  - split.
    + destruct args; [contradiction|discriminate].
    + intro rest. rewrite <- app_assoc, beta. reflexivity.
  - exact (rep _ _ rx).
Qed.

Lemma charged_twice {A R d X} :
  @Charged A R d -> EndRel (EndRel R) (twice X) (double d).
Proof.
  intros charge f F ff x a rx.
  change (R (core_apps (twice X) [f;x]) (d (F (F a)))).
  apply (charge _ _ _ (EApp f (EApp f x))).
  - split; [discriminate|intros [|y rest]; reflexivity].
  - exact (ff _ _ (ff _ _ rx)).
Qed.

Lemma charged_num k :
  forall (A : Type) (R : expr -> A -> Prop) d X, Charged R d ->
  EndRel (EndRel R) (EApp (render (Tower.num k)) X) (@count k A d).
Proof.
  induction k as [|k ih]; intros A R d X charge f F ff.
  - change (EndRel R (core_apps (render Tower.one) [X; f]) (delay d F)).
    apply (@charged_end A R d charge _ _ _ f).
    + split; [discriminate|intros [|y rest]; reflexivity].
    + exact ff.
  - change (EndRel R (core_apps (render Tower.power) [render (Tower.num k); X; f])
      (delay d (@count k (A -> A) (delay d) (double d) F))).
    apply (@charged_end A R d charge _ _ _ (EApp (EApp
      (EApp (render (Tower.num k)) (endo X)) (twice X)) f)).
    + split; [discriminate|intros [|y rest]; reflexivity].
    + pose proof (ih (A -> A) (EndRel R) (delay d) (endo X) (charged_end charge)) as big.
      exact (big _ _ (charged_twice charge) _ _ ff).
Qed.

Definition exact_head g e (k : nat) :=
  forall n, whnf_core_method (checker n [] []) true g e =
    if k <? n then Accept Z else Decline OutOfFuel.

Lemma charged_head g : Charged (exact_head g) S.
Proof.
  intros X b args out k [nonempty beta] cost [|[|n]]; [reflexivity|now apply app_zero|].
  rewrite batch_step by assumption. specialize (beta []). rewrite app_nil_r in beta.
  rewrite beta, cost. reflexivity.
Qed.

Lemma charged_id g : EndRel (exact_head g) id S.
Proof.
  intros x k cost [|[|n]]; [reflexivity|reflexivity|].
  change (whnf_core_method (checker (S n) [] []) true g x =
     if k <? S n then Accept Z else Decline OutOfFuel).
  apply cost.
Qed.

Definition beta k := @count k nat S S 0.

Theorem exact_whnf k g n :
  whnf_core_method (checker n [] []) true g (P k) =
    if beta k <? n then Accept Z else Decline OutOfFuel.
Proof.
  pose proof (charged_num k (render Squaring.ty) (@charged_head g)) as rep.
  exact (rep _ _ (@charged_id g) Z 0 ltac:(intros [|m]; reflexivity) n).
Qed.

Lemma beta_lower_bound k : Tower.tower k <= beta k.
Proof.
  pose proof (exact_whnf k empty_context (Tower.tower k)) as h.
  unfold P in h. rewrite (checker_whnf_lower_bound empty_context (Nat.le_refl _)) in h.
  destruct (Nat.ltb_spec (beta k) (Tower.tower k)); [discriminate|assumption].
Qed.

Lemma beta_positive k : 2 <= beta (10+k).
Proof.
  refine (Nat.le_trans _ _ _ _ (beta_lower_bound (10+k))).
  change (2 <= 2 ^ Tower.tower (9+k)).
  assert (h : forall n, 1 <= Tower.tower n).
  { induction n; [reflexivity|]. cbn [Tower.tower]. pose proof (Nat.pow_nonzero 2 (Tower.tower n) ltac:(lia)). lia. }
  replace 2 with (2^1) at 1 by reflexivity.
  apply Nat.pow_le_mono_r; [lia|apply h].
Qed.

Lemma exact_conversion k g n :
  defeq_method (checker (S n) [] []) g (P (10+k)) (P (10+k)) =
    if beta (10+k) <? n then Accept true else Decline OutOfFuel.
Proof.
  change (defeq_step (checker n [] []) n [] [] g (P (10+k)) (P (10+k)) = if beta (10+k) <? n then Accept true else Decline OutOfFuel).
  unfold defeq_step, core_quick. rewrite alpha_exhausted.
  assert (step : whnf_core_method (inference_only (checker n [] [])) true g (P (10+k)) =
    if beta (10+k) <? n then Accept Z else Decline OutOfFuel).
  { exact (exact_whnf _ _ _). }
  rewrite proof_check, step. destruct (Nat.ltb_spec (beta (10+k)) n).
  - pose proof (beta_positive k). destruct n as [|[|[|n]]]; try lia. reflexivity.
  - destruct n as [|[|[|n]]]; reflexivity.
Qed.

Theorem exact_infer k n :
  Checker.infer n [] [] (setup (10+k)) Call =
    if beta (10+k) + 2 <? n then Accept (P (10+k)) else Decline OutOfFuel.
Proof.
  destruct n as [|[|n]].
  - destruct (Nat.ltb_spec (beta (10+k) + 2) 0); [lia|reflexivity].
  - destruct (Nat.ltb_spec (beta (10+k) + 2) 1); [lia|reflexivity].
  - unfold Checker.infer.
    change (infer_step (checker (S n) [] []) (S n) [] [] true (setup (10+k)) Call =
      if beta (10+k) + 2 <? S (S n) then Accept (P (10+k)) else Decline OutOfFuel).
    unfold Call, setup. cbn [infer_step push_binding bound_context nth_error binding_type bind].
    rewrite lift_endo, lift_P. unfold endo. rewrite whnf_pi.
    cbn [bind]. unfold application_type_defeq. cbn [is_eager_reduce_argument].
    rewrite exact_conversion.
    replace (beta (10+k) + 2) with (S (S (beta (10+k)))) by lia.
    change (bind (bind (if beta (10+k) <? n then Accept true else Decline OutOfFuel)
      (fun ok => require ok TypeMismatch)) (fun _ => Accept (instantiate (lift 1 0 (P (10+k))) (EBVar 0))) =
      if beta (10+k) <? n then Accept (P (10+k)) else Decline OutOfFuel).
    unfold instantiate. rewrite subst_lift_skip, lift_zero.
    destruct (beta (10+k) <? n); reflexivity.
Qed.

Theorem first_accept k :
  let cutoff := beta (10+k) + 3 in
  Tower.tower (10+k) + 3 <= cutoff /\
  (forall n, n < cutoff -> Checker.infer n [] [] (setup (10+k)) Call = Decline OutOfFuel) /\
  (forall n, cutoff <= n -> Checker.infer n [] [] (setup (10+k)) Call = Accept (P (10+k))).
Proof.
  cbv zeta. pose proof (beta_lower_bound (10+k)). split; [lia|].
  split; intros n le; rewrite exact_infer; destruct (Nat.ltb_spec (beta (10+k)+2) n); [lia|reflexivity|reflexivity|lia].
Qed.
Print Assumptions exact_whnf.
Print Assumptions exact_conversion.
Print Assumptions exact_infer.
Print Assumptions first_accept.
End Threshold.
