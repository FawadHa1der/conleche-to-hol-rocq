(** Every existential LeanPort definitional equality in the empty
    environment, including arbitrary open telescopes and universes,
    has a finite comparison tree. No strengthening or DefEqInjectivity
    hypothesis occurs in the construction. *)
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import StrengthCompare StrengthPairs SubjectSpine
  StratFundamental SepCancel NestInversion.
Set Implicit Arguments.

Theorem empty_compare {U G x y} :
  VCtxWF venv_empty U G -> VIsDefEqU venv_empty U G x y -> Compare U G x y.
Proof.
  exact (@compare_exists empty_sorted_pi
    (context_spine empty_sorted_pi base_spine_inversion)
    (strat_finite empty_sorted_pi) U G x y).
Qed.

Print Assumptions empty_compare.
