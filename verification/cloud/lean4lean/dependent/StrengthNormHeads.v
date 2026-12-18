(** Weak-head stability of finite comparison bounds. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence.
From Joint Require Import NestNeutral NestHeads StratChain StratEndpoints
  Subject StrengthNorm StrengthNormLemmas.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma view_wh {U G x n} : View U G x n -> VWHNF venv_empty U vpat_empty G x.
Proof.
  intro h. destruct h.
  - apply VWHNF_sort.
  - apply VWHNF_forallE.
  - apply VWHNF_lam.
  - apply VWHNF_bvar.
  - apply neutral_normal. exact (norm_neutral H).
Qed.

Lemma norm_view {U G x n} :
  Norm U G x n -> VWHNF venv_empty U vpat_empty G x ->
  View U G x n \/ (exists P, VHasType venv_empty U G x P /\
    VHasType venv_empty U G P (VSort VLZero)).
Proof.
  intros h wh. destruct h.
  - right. exists P. auto.
  - left. now rewrite (VWHNF_whRedS wh H).
Qed.

Lemma wh_suffix {U G x y p} :
  VWHRedS venv_empty U vpat_empty G x y ->
  VWHRedS venv_empty U vpat_empty G x p ->
  VWHNF venv_empty U vpat_empty G p ->
  VWHRedS venv_empty U vpat_empty G y p.
Proof.
  intros h t wh. induction h as [|a b pre ih last]; [exact t|].
  pose proof (VRTC_to_hd ih) as path.
  inversion path as [|x0 y0 z0 step tail]; subst.
  - exfalso. exact (wh _ last).
  - rewrite (VWHRed_vpat_empty_determ last step). exact (VRTC_of_hd tail).
Qed.

Lemma norm_wh {U G x n y} :
  SortedPiCancellation venv_empty -> VCtxWF venv_empty U G ->
  Norm U G x n -> VWHRedS venv_empty U vpat_empty G x y ->
  Norm U G y n.
Proof.
  intros pi wg h red. destruct h.
  - exact (n_proof _ H (VIsDefEq_refl_r (subject_wh_star pi wg red H0))).
  - exact (n_wh (wh_suffix red H (view_wh H0)) H0).
Qed.

Lemma norm_wh_inv {U G x n y} :
  SortedPiCancellation venv_empty -> VCtxWF venv_empty U G ->
  VExprWF venv_empty U G x -> VWHRedS venv_empty U vpat_empty G x y ->
  Norm U G y n -> Norm U G x n.
Proof.
  intros pi wg [T tx] red h. destruct h.
  - pose proof (VDF_symm (subject_wh_star pi wg red tx)) as eq.
    exact (n_proof _ H (VIsDefEq_refl_r
      (strat_retype VEnvWF_empty strat_empty_sorts pi wg H0 eq))).
  - exact (n_wh (VRTC_trans red H) H0).
Qed.

Print Assumptions norm_view.
Print Assumptions norm_wh.
Print Assumptions norm_wh_inv.
