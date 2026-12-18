(** Both remaining tests begin with judgmental equations between closed
    propositions of Π shape at literal Sort 0. Product cancellation
    returns the domain and the dependent fibre at their own sorts.
    Generic argument reflection returns an equality of arbitrary terms.
    No SetTheory instance, postulated injectivity or completeness theorem
    is used to obtain these equivalences. *)
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence InjectivityPreservation.
From Joint Require Import StratChain StratClosed StratGeneric StrengthGuards SepFields.

Lemma strat_empty_sorts : SortedSortInjectivity venv_empty.
Proof.
  intros U G u v wg [s h].
  exact (empty_sort_inv wg (ex_intro _ (VSort s) h)).
Qed.

Lemma strat_empty_apart : SortedHeadDisjoint venv_empty.
Proof.
  intros U G u A B wg [s h].
  exact (empty_sort_forallE_inv wg (ex_intro _ (VSort s) h)).
Qed.

Theorem strat_empty_generic :
  DefEqInjectivity venv_empty <-> ClosedPiTest venv_empty /\ GenericBottomTest venv_empty.
Proof.
  exact (strat_generic_iff VEnvWF_empty (fun _ h => h) strat_empty_sorts strat_empty_apart).
Qed.

Theorem strat_empty_guarded :
  DefEqInjectivity venv_empty <-> guarded_products venv_empty /\ GenericBottomTest venv_empty.
Proof.
  exact (strat_generic_closed_iff VEnvWF_empty (fun _ h => h)
    strat_empty_sorts strat_empty_apart).
Qed.

Theorem strat_pure_guarded :
  (forall E, VEnvPureWF E -> DefEqInjectivity E) <->
    guarded_products venv_empty /\ GenericBottomTest venv_empty.
Proof.
  rewrite <- strat_empty_guarded. split.
  - intro all. exact (all venv_empty VEP_empty).
  - intros root E pure. exact (VEnvPureWF_DefEqInjectivity root pure).
Qed.

Print Assumptions strat_empty_generic.
Print Assumptions strat_empty_guarded.
Print Assumptions strat_pure_guarded.
