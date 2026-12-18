(** Logical consistency relative to the unmodified ConLeche set theory.
    Every consequence below displays its set-theory parameter explicitly.
    In contrast, no set-theory assumption occurs in empty_sorted_pi. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary Propagation SepSetModel.
Import ListNotations.
Set Implicit Arguments.

Section Consequences.
Context {V : Type} {ST : SetTheory V}.

Lemma no_empty_judgment {U G e} {rho : nat -> V} {ls} :
  VCtxWF venv_empty U G -> modelVal ls G rho ->
  ~ VHasType venv_empty U G e bottom_term.
Proof.
  intros wg h t. exact (model_excludes wg t h (model_reads (bottom_value ls rho))).
Qed.

Lemma model_empty_type {U G e A ls} {rho : nat -> V} :
  VCtxWF venv_empty U G -> modelVal ls G rho ->
  Reads ls rho A empty -> ~ VHasType venv_empty U G e A.
Proof. intros wg h r t. exact (model_excludes wg t h (model_reads r)). Qed.

End Consequences.

(** The proposition Π P : Prop, P has no closed proof, even with
    arbitrary free universe parameters. *)
Theorem relative_consistency (V : Type) (ST : SetTheory V) U e :
  ~ VHasType venv_empty U [] e bottom_term.
Proof.
  apply (@no_empty_judgment V ST U [] e (fun _ => pt) []); [exact I|constructor].
Qed.

Theorem relative_no_empty_sort_choice (V : Type) (ST : SetTheory V) U e u :
  ~ VHasType venv_empty U [] e (VForallE (VSort u) (VBVar 0)).
Proof.
  intro h.
  pose proof (proj2 (@modelEq_sound V ST [] U [] e e _
    I h (fun _ => pt) (mv_nil _ _))) as m.
  exact (not_mem_empty (app_mem_piV m (empty_mem_typeU (vlevel_eval [] u)))).
Qed.

Theorem relative_no_refutation (V : Type) (ST : SetTheory V) U G A p f :
  VCtxWF venv_empty U G ->
  (exists ls (rho : nat -> V), modelVal ls G rho) ->
  VHasType venv_empty U G p A ->
  ~ VHasType venv_empty U G f (VForallE A bottom_term).
Proof.
  intros wg [ls [rho hr]] hp hf.
  pose proof (proj2 (modelEq_sound wg hf hr)) as m.
  pose proof (app_mem_piV m (proj2 (modelEq_sound wg hp hr))) as bad.
  cbn [modelEval] in bad.
  exact (not_mem_empty (eq_ind _ (fun T => app (modelEval ls rho f)
    (modelEval ls rho p) ∈ˢ T) bad _ (model_reads (bottom_value ls rho)))).
Qed.

Print Assumptions relative_consistency.
Print Assumptions relative_no_empty_sort_choice.
Print Assumptions relative_no_refutation.
