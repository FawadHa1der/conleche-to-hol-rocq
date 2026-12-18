(** Exact remaining conditions for the pinned empty environment.
    Neither a set-theoretic model nor an assumed instance of injectivity
    is required for these equivalences. *)
From LeanPort Require Import PatternConfluence InjectivityPreservation.
From Joint Require Import StratChain StratClosed StrengthClosed TwoTests SepFields PullFields.

Theorem sort_fields_suffice E :
  VEnvWF E -> SortFields E -> (DefEqInjectivity E <-> ClosedTests E).
Proof.
  intros wf [sorts heads].
  apply reduce_to_two; [exact wf| |].
  - intros U G u v wg [w eq]. exact (sorts _ _ _ _ wg (ex_intro _ _ eq)).
  - intros U G u A B wg [w eq]. exact (heads _ _ _ _ _ wg (ex_intro _ _ eq)).
Qed.

Theorem empty_residual :
  DefEqInjectivity venv_empty <->
  ClosedPiTest venv_empty /\ constant_bottom_faithful venv_empty.
Proof. exact (sort_fields_suffice _ VEnvWF_empty empty_sort_fields). Qed.

Theorem pure_residual :
  (forall E, VEnvPureWF E -> DefEqInjectivity E) <->
  ClosedPiTest venv_empty /\ constant_bottom_faithful venv_empty.
Proof.
  rewrite <- empty_residual. split.
  - intro all. exact (all venv_empty VEP_empty).
  - intros root E pure. exact (VEnvPureWF_DefEqInjectivity root pure).
Qed.

Print Assumptions sort_fields_suffice.
Print Assumptions empty_residual.
Print Assumptions pure_residual.
