(** Full syntactic exclusion at every nonzero universe.
    More generally, a neutral type over a telescope containing only
    type variables cannot have a term unless it is propositional.
    Thus only impredicative bottom is left by this normalization method. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence.
From Joint Require Import SepCancel StratChain StratWhnf EmptyKernel Subject
  NestNeutral StratDecLevel SepTruthHead.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Definition TypesOnly (G : list VExpr) :=
  forall i A, VLookup G i A -> exists u, A = VSort u.

Lemma neutral_type_only {U G e A} :
  VCtxWF E U G -> TypesOnly G -> Neutral e -> VHasType E U G e A ->
  exists u, SortedEq E U G A (VSort u).
Proof.
  intros wg types n. revert A. induction n as [i|f x n ih]; intros A h.
  - destruct (VHasType_bvar_inv VEnvWF_empty wg h) as [B lk].
    destruct (types _ _ lk) as [u ->].
    exists u. exact (empty_unique wg h (VDF_bvar lk)).
  - destruct (VHasType_app_inv VEnvWF_empty wg h) as [D [C [t _]]].
    destruct (ih _ t) as [u [v eq]].
    exfalso. exact (@empty_sort_forallE_inv U G u D C wg
      (ex_intro _ _ (VDF_symm eq))).
Qed.

Theorem neutral_inhabited_only_prop {U G e A u} :
  VCtxWF E U G -> TypesOnly G ->
  VHasType E U G e A -> Neutral A -> VHasType E U G A (VSort u) ->
  vlevel_equiv u VLZero.
Proof.
  intros wg types t n a. destruct (strat_level_dec u VLZero) as [h|pos]; [exact h|].
  destruct (strat_positive_computes wg t a pos) as [x [r [_ hx]]].
  pose proof (VIsDefEq_refl_r (subject_wh_star empty_sorted_pi wg r t)) as tx.
  exfalso. destruct hx as [[l ->]|[[D [B ->]]|[[D [b ->]]|nx]]].
  - pose proof (empty_unique wg tx (VHasType_sort E U G l (VIsDefEq_sort_inv_l tx))) as eq.
    exact (proj1 (empty_neutral_disjoint wg n eq) _ eq_refl).
  - destruct (VHasType_forallE_inv VEnvWF_empty tx) as [[w d] [v b]].
    pose proof (empty_unique wg tx (VHasType_forallE d b)) as eq.
    exact (proj1 (empty_neutral_disjoint wg n eq) _ eq_refl).
  - destruct (VHasType_lam_inv VEnvWF_empty wg tx) as [[w d] [B bB]].
    pose proof (empty_unique wg tx (VHasType_lam d bB)) as eq.
    exact (proj2 (empty_neutral_disjoint wg n eq) _ _ eq_refl).
  - destruct (neutral_type_only wg types nx tx) as [l eq].
    exact (proj1 (empty_neutral_disjoint wg n eq) _ eq_refl).
Qed.

Lemma single_sort_only u : TypesOnly [VSort u].
Proof.
  intros i A lk. inversion lk; subst.
  - exists u; reflexivity.
  - match goal with l : VLookup [] _ _ |- _ => inversion l end.
Qed.

Definition selector_type u := VForallE (VSort u) (VBVar 0).

Theorem selector_prop_only {U e u} :
  VHasType E U [] e (selector_type u) -> vlevel_equiv u VLZero.
Proof.
  intros h. pose proof (VIsDefEq_weak (VSort u) (VEnvWF_closed VEnvWF_empty) h) as t.
  pose proof (@VHasType_bvar E U [VSort u] 0 _ (VLookupZero (VSort u) [])) as x.
  pose proof (@VHasType_app E U [VSort u] (vlift e) (VBVar 0)
    (VSort u) (VBVar 0) t x) as a.
  destruct (@VIsDefEq_isType E U [] _ _ _ VEnvWF_empty I h) as [v b].
  pose proof (proj1 (VHasType_forallE_inv VEnvWF_empty b)) as d.
  exact (@neutral_inhabited_only_prop U [VSort u] _ (VBVar 0) u
    (conj I d) (@single_sort_only u) a (neu_var 0) x).
Qed.

Corollary no_selector_succ U e u :
  ~ VHasType E U [] e (selector_type (VLSucc u)).
Proof. intros h. discriminate (selector_prop_only h []). Qed.

Print Assumptions neutral_inhabited_only_prop.
Print Assumptions selector_prop_only.
Print Assumptions no_selector_succ.
