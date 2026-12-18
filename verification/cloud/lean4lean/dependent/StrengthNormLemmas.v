(** Stability of finite observations under weakening and additional fuel. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence.
From Joint Require Import NestNeutral StrengthNorm.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma norm_weak_mut U :
  (forall G x m, Norm U G x m -> forall n k H, VCtxLiftN n k G H ->
    Norm U H (vliftN n k x) m) /\
  (forall G x m, View U G x m -> forall n k H, VCtxLiftN n k G H ->
    View U H (vliftN n k x) m) /\
  (forall G x m, NormNeutral U G x m -> forall n k H, VCtxLiftN n k G H ->
    NormNeutral U H (vliftN n k x) m).
Proof.
  apply Norm_mutind; cbn [vliftN]; intros.
  - eapply n_proof; [exact (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) v H0)|
      exact (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) v0 H0)].
  - eapply n_wh.
    + eapply VWHRedS_vpat_empty_ctx_irrel. exact (VWHRedS_vpat_empty_weakN n0 k v).
    + now apply H.
  - apply n_sort.
  - apply n_pi; [now apply H|]. apply H0. now apply VCtxLiftN_succ.
  - apply n_lam; [now apply H|]. apply H0. now apply VCtxLiftN_succ.
  - apply n_var.
  - apply n_neu. now apply H.
  - apply n_head.
  - apply n_app; [now apply H|now apply H0].
Qed.

Lemma norm_weak {U G x m n k H} :
  Norm U G x m -> VCtxLiftN n k G H -> Norm U H (vliftN n k x) m.
Proof. intros h step. exact (proj1 (norm_weak_mut U) G x m h n k H step). Qed.

Lemma view_weak {U G x m n k H} :
  View U G x m -> VCtxLiftN n k G H -> View U H (vliftN n k x) m.
Proof. intros h step. exact (proj1 (proj2 (norm_weak_mut U)) G x m h n k H step). Qed.

Lemma norm_neu_weak {U G x m n k H} :
  NormNeutral U G x m -> VCtxLiftN n k G H -> NormNeutral U H (vliftN n k x) m.
Proof. intros h step. exact (proj2 (proj2 (norm_weak_mut U)) G x m h n k H step). Qed.

Lemma norm_mono_mut U :
  (forall G x n, Norm U G x n -> forall m, n <= m -> Norm U G x m) /\
  (forall G x n, View U G x n -> forall m, n <= m -> View U G x m) /\
  (forall G x n, NormNeutral U G x n -> forall m, n <= m -> NormNeutral U G x m).
Proof.
  apply Norm_mutind; intros.
  - eapply n_proof; eassumption.
  - eapply n_wh; [eassumption|]. now apply H.
  - apply n_sort.
  - destruct m; [lia|]. apply n_pi; [apply H|apply H0]; lia.
  - destruct m; [lia|]. apply n_lam; [apply H|apply H0]; lia.
  - apply n_var.
  - destruct m; [lia|]. apply n_neu. apply H. lia.
  - apply n_head.
  - apply n_app; [now apply H|now apply H0].
Qed.

Lemma norm_mono {U G x n m} : Norm U G x n -> n <= m -> Norm U G x m.
Proof. intro h. exact (proj1 (norm_mono_mut U) G x n h m). Qed.

Lemma view_mono {U G x n m} : View U G x n -> n <= m -> View U G x m.
Proof. intro h. exact (proj1 (proj2 (norm_mono_mut U)) G x n h m). Qed.

Lemma norm_neu_mono {U G x n m} :
  NormNeutral U G x n -> n <= m -> NormNeutral U G x m.
Proof. intro h. exact (proj2 (proj2 (norm_mono_mut U)) G x n h m). Qed.

Lemma norm_neutral {U G x n} : NormNeutral U G x n -> Neutral x.
Proof. induction 1; constructor; auto. Qed.

Print Assumptions norm_weak.
Print Assumptions norm_mono.
Print Assumptions norm_neutral.
