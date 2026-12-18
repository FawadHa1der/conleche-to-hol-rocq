(** An assumption-free obstruction to closed proofs of the bottom type.

    Weak-head normalization in [Injectivity] explicitly stops at proofs.
    To see exactly which additional observation would settle consistency,
    apply a purported proof to one fresh proposition variable. The
    resulting term must take a beta step, and so must every reduct.
    This argument uses neither a model nor a choice principle. *)
From Stdlib Require Import List Arith.PeanoNat micromega.Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence.
From Joint Require Import SepCancel StratChain EmptyKernel Subject NestNeutral NestRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition truth_prop := VSort VLZero.
Definition truth_ctx := [truth_prop].
Definition truth_var := VBVar 0.
Local Abbreviation E := venv_empty.

Lemma truth_ctx_wf U : VCtxWF E U truth_ctx.
Proof.
  split; [exact I|exists (VLSucc VLZero)].
  exact (VHasType_sort E U [] VLZero I).
Qed.

Lemma truth_var_prop U : VHasType E U truth_ctx truth_var truth_prop.
Proof. exact (VDF_bvar (VLookupZero truth_prop [])). Qed.

Lemma truth_fresh {U e} : VHasType E U [] e strat_bottom ->
  VHasType E U truth_ctx (VApp (vlift e) truth_var) truth_var.
Proof.
  intros h. pose proof (VIsDefEq_weak truth_prop (VEnvWF_closed VEnvWF_empty) h) as t.
  pose proof (@VHasType_app E U truth_ctx (vlift e) truth_var truth_prop (VBVar 0)
    t (truth_var_prop U)) as a.
  exact a.
Qed.

Lemma truth_intro {U x} : VHasType E U truth_ctx x truth_var ->
  VHasType E U [] (VLam truth_prop x) strat_bottom.
Proof.
  intros h. exact (VHasType_lam (VHasType_sort E U [] VLZero I) h).
Qed.

Lemma truth_no_sort {U l} : ~ VHasType E U truth_ctx (VSort l) truth_var.
Proof.
  intros t. pose proof (empty_unique (truth_ctx_wf U) t
    (VHasType_sort E U truth_ctx l (VIsDefEq_sort_inv_l t))) as eq.
  exact (proj1 (empty_neutral_disjoint (truth_ctx_wf U) (neu_var 0) eq) _ eq_refl).
Qed.

Lemma truth_no_pi {U A B} : ~ VHasType E U truth_ctx (VForallE A B) truth_var.
Proof.
  intros t. destruct (VHasType_forallE_inv VEnvWF_empty t) as [[u a] [v b]].
  pose proof (empty_unique (truth_ctx_wf U) t (VHasType_forallE a b)) as eq.
  exact (proj1 (empty_neutral_disjoint (truth_ctx_wf U) (neu_var 0) eq) _ eq_refl).
Qed.

Lemma truth_no_lam {U A b} : ~ VHasType E U truth_ctx (VLam A b) truth_var.
Proof.
  intros t. destruct (VHasType_lam_inv VEnvWF_empty (truth_ctx_wf U) t) as [[u a] [B c]].
  pose proof (empty_unique (truth_ctx_wf U) t (VHasType_lam a c)) as eq.
  exact (proj2 (empty_neutral_disjoint (truth_ctx_wf U) (neu_var 0) eq) _ _ eq_refl).
Qed.

Lemma truth_no_function_head {U A B e} :
  VHasType E U truth_ctx e (VForallE A B) -> headStep e = None ->
  exists C b, e = VLam C b.
Proof.
  revert A B. induction e as [i|l|c us|f ih a ka|C ih b kb|C ih D jd];
    intros A B h done.
  - destruct (VHasType_bvar_inv VEnvWF_empty (truth_ctx_wf U) h) as [T lk].
    inversion lk; subst.
    + exfalso. apply (@empty_sort_forallE_inv U truth_ctx VLZero A B (truth_ctx_wf U)).
      destruct (empty_unique (truth_ctx_wf U) (truth_var_prop U) h) as [u eq].
      exists (VSort u). exact eq.
    + match goal with l : VLookup [] _ _ |- _ => inversion l end.
  - exfalso. apply (@empty_sort_forallE_inv U truth_ctx (VLSucc l) A B (truth_ctx_wf U)).
    destruct (empty_unique (truth_ctx_wf U)
      (VHasType_sort E U truth_ctx l (VIsDefEq_sort_inv_l h)) h) as [u eq].
    exists (VSort u); exact eq.
  - destruct (VHasType_const_inv VEnvWF_empty (truth_ctx_wf U) h) as [ci [e _]].
    discriminate.
  - destruct (VHasType_app_inv VEnvWF_empty (truth_ctx_wf U) h) as [X [Y [tf tx]]].
    cbn [headStep] in done. destruct (headStep f) eqn:k; [discriminate|].
    destruct (ih _ _ tf eq_refl) as [C [b ->]]. discriminate.
  - exists C,b. reflexivity.
  - destruct (VHasType_forallE_inv VEnvWF_empty h) as [[u a] [v b]].
    exfalso. apply (@empty_sort_forallE_inv U truth_ctx (VLIMax u v) A B (truth_ctx_wf U)).
    destruct (empty_unique (truth_ctx_wf U) (VHasType_forallE a b) h) as [s eq].
    exists (VSort s); exact eq.
Qed.

Print Assumptions truth_no_function_head.

Lemma truth_step {U x} :
  VHasType E U truth_ctx x truth_var ->
  exists y, headStep x = Some y /\ VHasType E U truth_ctx y truth_var.
Proof.
  intros h. destruct (headStep x) as [y|] eqn:r.
  - exists y. split; [reflexivity|].
    exact (VIsDefEq_refl_r (subject_wh empty_sorted_pi (truth_ctx_wf U)
      (headStep_sound r) h)).
  - exfalso. destruct x as [i|u|c us|f a|A b|A B].
    + destruct (VHasType_bvar_inv VEnvWF_empty (truth_ctx_wf U) h) as [T lk].
      inversion lk; subst.
      * pose proof (empty_unique (truth_ctx_wf U) h (truth_var_prop U)) as eq.
        exact (proj1 (empty_neutral_disjoint (truth_ctx_wf U) (neu_var 0) eq) _ eq_refl).
      * match goal with l : VLookup [] _ _ |- _ => inversion l end.
    + exact (truth_no_sort h).
    + destruct (VHasType_const_inv VEnvWF_empty (truth_ctx_wf U) h) as [ci [e _]].
      discriminate.
    + destruct (VHasType_app_inv VEnvWF_empty (truth_ctx_wf U) h) as [X [Y [tf tx]]].
      cbn [headStep] in r. destruct (headStep f) eqn:k; [discriminate|].
      destruct (truth_no_function_head tf k) as [C [b ->]]. discriminate.
    + exact (truth_no_lam h).
    + exact (truth_no_pi h).
Qed.

Theorem truth_diverges {U x} :
  VHasType E U truth_ctx x truth_var -> forall n, headRun n x = None.
Proof.
  intros h n. revert x h. induction n as [|n ih]; intros x t; [reflexivity|].
  destruct (truth_step t) as [y [r ty]].
  cbn [headRun]. rewrite r. exact (ih y ty).
Qed.

Definition SyntacticConsistency :=
  forall U e, ~ VHasType E U [] e strat_bottom.

Theorem truth_exact : SyntacticConsistency <->
  forall U x, VHasType E U truth_ctx x truth_var -> exists n y, headRun n x = Some y.
Proof.
  split.
  - intros h U x t. exfalso. exact (h U _ (truth_intro t)).
  - intros h U e t. destruct (h U _ (truth_fresh t)) as [n [x r]].
    rewrite (truth_diverges (truth_fresh t)) in r; discriminate.
Qed.

Theorem truth_applied {U e n t} :
  headRun n (VApp (vlift e) truth_var) = Some t ->
  ~ VHasType E U [] e strat_bottom.
Proof.
  intros r h. rewrite (truth_diverges (truth_fresh h)) in r; discriminate.
Qed.

Print Assumptions truth_diverges.
Print Assumptions truth_exact.
Print Assumptions truth_applied.
