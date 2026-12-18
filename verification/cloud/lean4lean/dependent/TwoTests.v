(** The two remaining tests have closed inputs. The first recovers
    *syntactic* domain and fibre equalities in the open telescope.
    The second removes an argument whose type need not have a closed point. *)
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence InjectivityPreservation.
From ConLeche Require Import SetTheory.
From Joint Require Import StratChain StratReduction StratClosed StrengthReduction
  StrengthClosed EquationsFields.

Definition ClosedTests E : Prop :=
  ClosedPiTest E /\ constant_bottom_faithful E.

Theorem reduce_to_two E :
  VEnvWF E -> SortedSortInjectivity E -> SortedHeadDisjoint E ->
  (DefEqInjectivity E <-> ClosedTests E).
Proof.
  intros wf sorts apart. unfold ClosedTests.
  rewrite (injectivity_iff_constant wf), <- (strat_closed_products_iff wf).
  tauto.
Qed.

Theorem pointed_two_tests {V : Type} (ST : SetTheory V) :
  DefEqInjectivity venv_empty <-> ClosedTests venv_empty.
Proof.
  apply reduce_to_two; [exact VEnvWF_empty| |].
  - intros U G u v wg [w eq].
    exact (@pointed_sort_inv V ST U G u v wg (ex_intro _ _ eq)).
  - intros U G u A B wg [w eq].
    exact (@pointed_sort_forallE_inv V ST U G u A B wg (ex_intro _ _ eq)).
Qed.

Theorem pure_two_tests {V : Type} (ST : SetTheory V) :
  (forall E, VEnvPureWF E -> DefEqInjectivity E) <-> ClosedTests venv_empty.
Proof.
  rewrite <- (pointed_two_tests ST).
  split.
  - intro all. exact (all venv_empty VEP_empty).
  - intros root E pure. exact (VEnvPureWF_DefEqInjectivity root pure).
Qed.

Print Assumptions reduce_to_two.
Print Assumptions pointed_two_tests.
Print Assumptions pure_two_tests.
