(** Discharging LeanPort's structural assumption in the empty environment.

    No parameters. The proof uses the original VIsDefEq and the exact
    DefEqInjectivity record, including both depth annotations and both
    directions of arbitrary-cut weakening. Closure under pure extensions
    uses LeanPort's own preservation theorem. *)
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence InjectivityPreservation.
From Joint Require Import SepCancel StrengthNorm SubjectSpine NestInversion
  StratFundamental StrengthPairs ReadTree RecoverTyping StrengthReduction
  EmptyKernel StrengthClosed.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem empty_normalization : FiniteNormalization.
Proof. exact (strat_finite empty_sorted_pi). Qed.

Theorem empty_spines : ContextSpineInversion.
Proof. exact (context_spine empty_sorted_pi base_spine_inversion). Qed.

Theorem empty_comparison : TreesExist.
Proof. exact (compare_exists empty_sorted_pi empty_spines empty_normalization). Qed.

Theorem empty_down : DownAt.
Proof. exact (trees_transport empty_comparison). Qed.

Theorem empty_injectivity : DefEqInjectivity venv_empty.
Proof. exact (proj2 empty_only_typed empty_down). Qed.

Corollary empty_weakening : inverse_weakening venv_empty.
Proof. exact (@defeq_weakN_iff _ empty_injectivity). Qed.

Corollary empty_constant_bottom : constant_bottom_faithful venv_empty.
Proof. exact (proj1 empty_one_test empty_injectivity). Qed.

Theorem pure_injectivity E : VEnvPureWF E -> DefEqInjectivity E.
Proof. exact (@VEnvPureWF_DefEqInjectivity E empty_injectivity). Qed.

Print Assumptions empty_normalization.
Print Assumptions empty_spines.
Print Assumptions empty_comparison.
Print Assumptions empty_down.
Print Assumptions empty_injectivity.
Print Assumptions empty_weakening.
Print Assumptions empty_constant_bottom.
Print Assumptions pure_injectivity.
