(** The hypothesis frontier for the set-theoretic syntax model.
    [dec] is informative excluded middle, used for raw syntax decoding.
    [SetTheory] includes the universe hierarchy. Neither is assumed globally. *)
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence InjectivityPreservation.
From ConLeche Require Import SetTheory.
From Joint Require Import StratChain StratReduction StratClosed StratEndpoints
  DepthForcesSorts Residual StrengthClosed EquationsCancel PullFields.

Theorem from_pi_only :
  SortedPiCancellation venv_empty ->
  DepthPiField venv_empty /\
  (DefEqInjectivity venv_empty <-> constant_bottom_faithful venv_empty).
Proof.
  intro pi. split.
  - exact (@strat_pi_inversion _ VEnvWF_empty strat_empty_sorts pi).
  - rewrite empty_residual.
    pose proof (proj1 (strat_closed_products_iff VEnvWF_empty) pi).
    tauto.
Qed.

Section Model.
Context {V : Type} (ST : SetTheory V) (dec : forall P : Prop, {P} + {~P}).
Local Abbreviation pi := (@syntactic_pi_cancellation V ST dec).

Theorem three_fields : SortFields venv_empty /\ DepthPiField venv_empty.
Proof. exact (conj empty_sort_fields (proj1 (from_pi_only pi))). Qed.

Theorem displayed_unique U G x A B :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A -> VHasType venv_empty U G x B ->
  SortedEq venv_empty U G A B.
Proof. exact (@strat_unique _ _ _ _ _ _ VEnvWF_empty strat_empty_sorts pi). Qed.

Theorem displayed_residual :
  DefEqInjectivity venv_empty <-> constant_bottom_faithful venv_empty.
Proof. exact (proj2 (from_pi_only pi)). Qed.

Theorem displayed_pure_residual :
  (forall E, VEnvPureWF E -> DefEqInjectivity E) <->
    constant_bottom_faithful venv_empty.
Proof.
  rewrite <- displayed_residual. split.
  - intro all. exact (all venv_empty VEP_empty).
  - intros root E pure. exact (VEnvPureWF_DefEqInjectivity root pure).
Qed.
End Model.

Print Assumptions from_pi_only.
Print Assumptions three_fields.
Print Assumptions displayed_unique.
Print Assumptions displayed_residual.
Print Assumptions displayed_pure_residual.
