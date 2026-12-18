(** A natural bound for comparing a pair. A term with normalization
    depth n has weight 2n. A neutral spine whose arguments all have
    depth n has weight 2n+1. Adding a fresh variable to a bare variable
    may cost one, but removing the opposite lambda saves two. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence.
From Joint Require Import NestNeutral NestHeads NestSpine StrengthNorm
  StrengthNormLemmas.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Definition Switch (U : nat) (G H : list VExpr) :=
  exists D Q A B u, G = D ++ A :: Q /\ H = D ++ B :: Q /\
    VIsDefEq E U Q A B (VSort u).

Lemma switch_ty U G H x T :
  Switch U G H -> VHasType E U G x T -> VHasType E U H x T.
Proof.
  intros [D [Q [A [B [u [-> [-> eq]]]]]]] tx.
  exact (@VIsDefEq_defeqDF_l' E U Q A B u D x x T (VEnvWF_closed VEnvWF_empty) eq tx).
Qed.

Lemma switch_cons U G H A :
  Switch U G H -> Switch U (A :: G) (A :: H).
Proof.
  intros [D [Q [B [C [u [-> [-> eq]]]]]]].
  exists (A :: D), Q, B, C, u. auto.
Qed.

Lemma switch_norm U :
  (forall G x n, Norm U G x n -> forall H, Switch U G H -> Norm U H x n) /\
  (forall G x n, View U G x n -> forall H, Switch U G H -> View U H x n) /\
  (forall G x n, NormNeutral U G x n -> forall H, Switch U G H -> NormNeutral U H x n).
Proof.
  apply Norm_mutind; intros.
  - eapply n_proof; [exact (switch_ty H0 v)|exact (switch_ty H0 v0)].
  - eapply n_wh.
    + eapply VWHRedS_vpat_empty_ctx_irrel. exact v.
    + now apply H.
  - apply n_sort.
  - apply n_pi; [now apply H|apply H0; now apply switch_cons].
  - apply n_lam; [now apply H|apply H0; now apply switch_cons].
  - apply n_var.
  - apply n_neu. now apply H.
  - apply n_head.
  - apply n_app; [now apply H|now apply H0].
Qed.

Lemma norm_cast {U G A B x n u} :
  VIsDefEq E U G A B (VSort u) ->
  Norm U (A :: G) x n -> Norm U (B :: G) x n.
Proof.
  intros eq h. apply (proj1 (switch_norm U) _ _ _ h).
  exists [], G, A, B, u. auto.
Qed.

Inductive Bound (U : nat) (G : list VExpr) (x : VExpr) : nat -> Prop :=
| b_norm n : Norm U G x n -> Bound U G x (2*n)
| b_spine n : NormNeutral U G x n -> Bound U G x (2*n + 1).

Inductive Inspect (U : nat) (G : list VExpr) : VExpr -> nat -> Prop :=
| i_sort u d : Inspect U G (VSort u) d
| i_pi A B n :
    Norm U G A n -> Norm U (A :: G) B n ->
    Inspect U G (VForallE A B) (2*S n)
| i_lam A b n :
    Norm U G A n -> Norm U (A :: G) b n ->
    Inspect U G (VLam A b) (2*S n)
| i_neu x n d :
    NormNeutral U G x n -> 2*n <= d ->
    ((exists i, x = VBVar i) \/ 2*n < d) ->
    Inspect U G x d.

Lemma inspect_wh {U G x n} : Inspect U G x n -> VWHNF E U vpat_empty G x.
Proof.
  destruct 1.
  - apply VWHNF_sort.
  - apply VWHNF_forallE.
  - apply VWHNF_lam.
  - apply neutral_normal. exact (norm_neutral H).
Qed.

Lemma inspect_view {U G x n} : View U G x n -> Inspect U G x (2*n).
Proof.
  destruct 1.
  - apply i_sort.
  - now apply i_pi.
  - now apply i_lam.
  - apply (i_neu (n := 0)); [apply n_head|lia|left; eauto].
  - eapply i_neu; [exact H|lia|right;lia].
Qed.

Lemma inspect_bound {U G x d} :
  Bound U G x d ->
  (exists P, VHasType E U G P (VSort VLZero) /\ VHasType E U G x P) \/
  (exists p, VWHRedS E U vpat_empty G x p /\ Inspect U G p d).
Proof.
  destruct 1 as [n h|n h].
  - destruct h.
    + left. exists P. auto.
    + right. exists p. split; [exact H|now apply inspect_view].
  - right. exists x. split; [exact VRTC_rfl|].
    eapply i_neu; [exact h|lia|right;lia].
Qed.

Lemma inspect_pi {U G A B d} :
  Inspect U G (VForallE A B) d ->
  exists n, d = 2*S n /\ Norm U G A n /\ Norm U (A :: G) B n.
Proof.
  intro h. inversion h; subst.
  - eexists; auto.
  - match goal with h : NormNeutral _ _ (VForallE _ _) _ |- _ => inversion h end.
Qed.

Lemma inspect_lam {U G A B d} :
  Inspect U G (VLam A B) d ->
  exists n, d = 2*S n /\ Norm U G A n /\ Norm U (A :: G) B n.
Proof.
  intro h. inversion h; subst.
  - eexists; auto.
  - match goal with h : NormNeutral _ _ (VLam _ _) _ |- _ => inversion h end.
Qed.

Lemma bound_fresh {U G x n} (A : VExpr) :
  NormNeutral U G x n ->
  Bound U (A :: G) (VApp (vlift x) (VBVar 0)) (2*n + 1).
Proof.
  intro h. apply b_spine. apply n_app.
  - exact (norm_neu_weak h (VCtxLiftN_one A G)).
  - exact (n_wh VRTC_rfl (n_var U (A :: G) 0 n)).
Qed.

Print Assumptions norm_cast.
Print Assumptions inspect_bound.
Print Assumptions bound_fresh.
