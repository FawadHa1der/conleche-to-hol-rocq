(** Universe coherence for arbitrary LeanPort terms in arbitrary
    well-formed contexts of the empty environment. It relates two derivations
    that do not have to share any typing rule or conversion information.
    This does not assert equality of the types themselves. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From ConLeche Require Import SetTheory.
From Joint Require Import StrengthRank StrengthEval.
Import ListNotations.
Set Implicit Arguments.

Section Levels.
Context {V : Type} `{ST : SetTheory V}.

Lemma term_has_shape {U G x A u ls rho} :
  VCtxWF venv_empty U G -> VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort u) ->
  rankVal ls G rho ->
  shape (vlevel_eval ls u) (rankEval ls rho x).
Proof.
  intros wg tx ta val.
  exact (rank_shape (rankEq_type (rankEq_sound wg ta) val)
    (proj2 (rankEq_sound wg tx val))).
Qed.

Theorem defeq_levels {U G x y A B u v} :
  VCtxWF venv_empty U G -> VIsDefEqU venv_empty U G x y ->
  VHasType venv_empty U G x A -> VHasType venv_empty U G y B ->
  VHasType venv_empty U G A (VSort u) -> VHasType venv_empty U G B (VSort v) ->
  vlevel_equiv u v.
Proof.
  intros wg eq tx ty ta tb ls.
  destruct (@rankEq_test V ST ls U G x y wg eq) as [rho [val h]].
  pose proof (term_has_shape wg tx ta val) as hx.
  rewrite h in hx. exact (shape_unique hx (term_has_shape wg ty tb val)).
Qed.

Corollary term_level_unique {U G x A B u v} :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A -> VHasType venv_empty U G x B ->
  VHasType venv_empty U G A (VSort u) -> VHasType venv_empty U G B (VSort v) ->
  vlevel_equiv u v.
Proof.
  intros wg ta tb hua hvb.
  exact (defeq_levels wg (ex_intro _ A ta) ta tb hua hvb).
Qed.

Corollary defeq_proofs {U G x y A B v} :
  VCtxWF venv_empty U G -> VIsDefEqU venv_empty U G x y ->
  VHasType venv_empty U G x A -> VHasType venv_empty U G y B ->
  VHasType venv_empty U G A (VSort VLZero) -> VHasType venv_empty U G B (VSort v) ->
  vlevel_equiv VLZero v.
Proof. exact defeq_levels. Qed.

Corollary types_never_proofs {U G x A u} :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x (VSort u) -> VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort VLZero) -> False.
Proof.
  intros wg tx px pa.
  pose proof (VHasType_sort venv_empty U G u (VIsDefEq_sort_r VEnvWF_empty wg tx)) as hu.
  discriminate (term_level_unique wg tx px hu pa []).
Qed.

Corollary sorted_equal_levels {U G x y u v} :
  VCtxWF venv_empty U G -> VIsDefEqU venv_empty U G x y ->
  VHasType venv_empty U G x (VSort u) -> VHasType venv_empty U G y (VSort v) ->
  vlevel_equiv u v.
Proof.
  intros wg eq tx ty ls.
  pose proof (VHasType_sort venv_empty U G u (VIsDefEq_sort_r VEnvWF_empty wg tx)) as hu.
  pose proof (VHasType_sort venv_empty U G v (VIsDefEq_sort_r VEnvWF_empty wg ty)) as hv.
  exact (Nat.succ_inj _ _ (defeq_levels wg eq tx ty hu hv ls)).
Qed.
End Levels.

Print Assumptions term_has_shape.
Print Assumptions defeq_levels.
Print Assumptions term_level_unique.
Print Assumptions types_never_proofs.
Print Assumptions sorted_equal_levels.
