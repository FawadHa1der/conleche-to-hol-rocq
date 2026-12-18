(** Matching heads for the reducibility argument. Every conversion
    premise is a judgment of the source calculus. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas PatternConfluence.
From Joint Require Import StratChain StratUnique StratEndpoints Subject
  PointSort SubjectHeads NestNeutral NestHeads StrengthNorm StrengthNormLemmas.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma strat_head_eq {U G P Q X Y} :
  SortedPiCancellation venv_empty -> VCtxWF venv_empty U G -> SortedEq venv_empty U G P Q ->
  VWHRedS venv_empty U vpat_empty G P X ->
  VWHRedS venv_empty U vpat_empty G Q Y ->
  SortedEq venv_empty U G X Y.
Proof.
  intros pi wg [u h] left right. exists u.
  exact (VDF_trans (VDF_symm (subject_wh_star pi wg left (VIsDefEq_refl_l h)))
    (VDF_trans h (subject_wh_star pi wg right (VIsDefEq_refl_r h)))).
Qed.

Theorem strat_pi_both {U G P Q A B C D} :
  SortedPiCancellation venv_empty -> VCtxWF venv_empty U G ->
  SortedEq venv_empty U G P Q ->
  VWHRedS venv_empty U vpat_empty G P (VForallE A B) ->
  VWHRedS venv_empty U vpat_empty G Q (VForallE C D) ->
  SortedEq venv_empty U G A C /\ SortedEq venv_empty U (A :: G) B D.
Proof. intros pi wg h p q. exact (pi _ _ _ _ _ _ wg (strat_head_eq pi wg h p q)). Qed.

Lemma strat_neutral_disjoint_sort {U G e u} :
  VCtxWF venv_empty U G -> Neutral e -> ~ SortedEq venv_empty U G e (VSort u).
Proof.
  intros wg ne [v h].
  destruct (subject_sort wg (ex_intro _ _ h)) as [w [r _]].
  pose proof (VWHNF_whRedS (@neutral_normal U G e ne) r) as eq.
  subst e. inversion ne.
Qed.

Lemma strat_neutral_disjoint_pi {U G e A B} :
  VCtxWF venv_empty U G -> Neutral e -> ~ SortedEq venv_empty U G e (VForallE A B).
Proof.
  intros wg ne [v h]. exact (neutral_disjoint_pi wg ne (ex_intro _ _ h)).
Qed.

Lemma strat_neutral_norm {U G x n} :
  NormNeutral U G x n -> Norm U G x (S n).
Proof. intros h. exact (n_wh VRTC_rfl (n_neu h)). Qed.

Print Assumptions strat_head_eq.
Print Assumptions strat_pi_both.
Print Assumptions strat_neutral_disjoint_sort.
Print Assumptions strat_neutral_disjoint_pi.
