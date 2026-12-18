(** Every residual condition on DefEqInjectivity can be stated entirely
    with empty-context judgments. The key is to guard the *output* of a
    product observation by explicit closed typings of both components.
    This permits reopening a telescope by β, without using type uniqueness
    or any injectivity premise in the sufficiency direction. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StrengthReduction StrengthClosed
  StratChain StratReduction StratClosed.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma enclose_typed E U G x y T :
  VCtxWF E U G -> VIsDefEq E U G x y T ->
  VIsDefEq E U [] (enclose G x) (enclose G y) (strat_abstract G T).
Proof.
  revert x y T. induction G as [|A G ih]; intros x y T wg h.
  - exact h.
  - destruct wg as [tail [u ha]].
    exact (ih _ _ _ tail (VDF_lamDF ha h)).
Qed.

Lemma reopen_typed E U G x y T :
  VEnvClosed E -> VCtxWF E U G ->
  VHasType E U G x T -> VHasType E U G y T ->
  VIsDefEq E U [] (enclose G x) (enclose G y) (strat_abstract G T) ->
  VIsDefEq E U G x y T.
Proof.
  intro cl. revert x y T. induction G as [|A G ih]; intros x y T wg tx ty eq.
  - exact eq.
  - destruct wg as [tail [u ha]].
    exact (apply_at_fresh cl
      (ih _ _ _ tail (VDF_lamDF ha tx) (VDF_lamDF ha ty) eq) tx ty).
Qed.

(** Both tests are made with the full telescope still closed. In
    particular the second component test comes with a common outer
    domain A, not two possibly incompatible contexts. *)
Definition guarded_components E U G x y :=
  forall u v,
    VHasType E U [] (enclose G x) (strat_abstract G (VSort u)) ->
    VHasType E U [] (enclose G y) (strat_abstract G (VSort v)) ->
    vlevel_equiv u v /\
    VIsDefEq E U [] (enclose G x) (enclose G y) (strat_abstract G (VSort u)).

Definition guarded_products E : Prop :=
  forall U G A B A' B',
    SealedEq E U G (VForallE A B) (VForallE A' B') ->
    guarded_components E U G A A' /\ guarded_components E U (A :: G) B B'.

Lemma components_necessary E U G x y :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  SortedEq E U G x y -> guarded_components E U G x y.
Proof.
  intros wf inj wg [s h] u v tx ty.
  pose proof (@VIsDefEqU_of_l E U [] _ _ _ wf inj I
    (ex_intro _ _ (enclose_typed wg h)) tx) as eq.
  split; [|exact eq].
  destruct (@VIsDefEq_uniq_same E U [] _ _ _ _ _ wf inj I eq ty) as [w hw].
  destruct (proj1 (strat_injectivity_iff wf) inj) as [_ [pi _]].
  destruct (@strat_open E U G (VSort u) (VSort v) wf pi (ex_intro _ _ hw))
    as [_ [z hz]].
  exact (defeq_sort_inv inj wg (ex_intro _ _ hz)).
Qed.

Lemma products_necessary E :
  VEnvWF E -> DefEqInjectivity E -> guarded_products E.
Proof.
  intros wf inj U G A B A' B' h.
  destruct (proj1 (strat_injectivity_iff wf) inj) as [_ [pi _]].
  destruct (strat_unseal_eq wf pi h) as [wg eq].
  destruct (pi _ _ _ _ _ _ wg eq) as [[u ha] hb].
  split.
  - exact (components_necessary wf inj wg (ex_intro _ _ ha)).
  - exact (components_necessary wf inj (strat_cons wg (VIsDefEq_refl_l ha)) hb).
Qed.

Lemma components_sufficient E U G x y :
  VEnvWF E -> VCtxWF E U G -> VIsType E U G x -> VIsType E U G y ->
  guarded_components E U G x y -> SortedEq E U G x y.
Proof.
  intros wf wg [u tx] [v ty] test.
  destruct (test u v (enclose_typed wg tx) (enclose_typed wg ty)) as [levels eq].
  pose proof (@VDF_sortDF E U G v u (VIsDefEq_sort_r wf wg ty)
    (VIsDefEq_sort_r wf wg tx) (vlevel_equiv_symm levels)) as conv.
  exists u. exact (reopen_typed (VEnvWF_closed wf) wg tx (VDF_defeqDF conv ty) eq).
Qed.

Theorem products_sufficient E :
  VEnvWF E -> guarded_products E -> SortedPiCancellation E.
Proof.
  intros wf test U G A B A' B' wg [s h].
  destruct (test _ _ _ _ _ _ (strat_seal_eq wf wg (ex_intro _ _ h))) as [dom cod].
  destruct (VHasType_forallE_inv wf (VIsDefEq_refl_l h)) as [ta tb].
  destruct (VHasType_forallE_inv wf (VIsDefEq_refl_r h)) as [ta' [v tb']].
  destruct (components_sufficient wf wg ta ta' dom) as [u eq].
  split; [exists u; exact eq|].
  pose proof (VHasType_defeq_l (VEnvWF_closed wf) (VDF_symm eq) tb') as ty.
  exact (components_sufficient wf (strat_cons wg (VIsDefEq_refl_l eq)) tb
    (ex_intro _ v ty) cod).
Qed.

(** The list G in these four conditions is merely a syntactic parameter
    for constructing closed terms. All VIsDefEq, VHasType and VIsDefEqU
    judgments in them have precisely [] as term-variable context. *)
Theorem injectivity_iff_empty_judgments E :
  VEnvWF E ->
  (DefEqInjectivity E <->
    ClosedSortTest E /\ guarded_products E /\ ClosedHeadTest E /\
    constant_bottom_faithful E).
Proof.
  intro wf. split.
  - intro inj.
    destruct (proj1 (strat_closed_injectivity_iff wf) inj) as [sorts [_ [apart _]]].
    destruct (proj1 (injectivity_iff_constant wf) inj) as [_ [_ [_ constant]]].
    exact (conj sorts (conj (products_necessary wf inj) (conj apart constant))).
  - intros [sorts [guard [apart constant]]].
    exact (proj2 (injectivity_iff_constant wf)
      (conj (strat_test_sorts wf sorts) (conj (products_sufficient wf guard)
        (conj (strat_test_heads wf apart) constant)))).
Qed.

Corollary empty_injectivity_iff_empty_judgments :
  DefEqInjectivity venv_empty <->
  ClosedSortTest venv_empty /\ guarded_products venv_empty /\
  ClosedHeadTest venv_empty /\ constant_bottom_faithful venv_empty.
Proof. exact (injectivity_iff_empty_judgments VEnvWF_empty). Qed.

Print Assumptions reopen_typed.
Print Assumptions components_sufficient.
Print Assumptions products_sufficient.
Print Assumptions injectivity_iff_empty_judgments.
Print Assumptions empty_injectivity_iff_empty_judgments.
