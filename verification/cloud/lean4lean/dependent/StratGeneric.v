(** Binding an arbitrary typed equality into a proposition.
    Under z : ⊥ᵤ the type T of the closed endpoints x and y may itself
    depend on z. Bind a fresh predicate of that very type, and compare

       Π z : ⊥ᵤ, Π P : T z → Prop, P x
       Π z : ⊥ᵤ, Π P : T z → Prop, P y

    at literal Sort 0 in the empty context. The last application occurs
    at the universe of propositions, so its head cannot disappear via
    proof irrelevance in the necessity proof. The construction never
    chooses an inhabitant of ⊥ᵤ, or a closed version of T. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StratChain StratReduction StratClosed StratNeutral
  StrengthReduction StrengthClosed StrengthGuards.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition strat_predicate T := VForallE T (VSort VLZero).
Definition strat_generic T x :=
  VForallE (strat_predicate T) (VApp (VBVar 0) (vlift x)).
Definition strat_bind u T x := VForallE (bottom_at u) (strat_generic T x).

Definition GenericBottomTest E : Prop :=
  forall U u T x y, vclosed x -> vclosed y ->
    VIsDefEq E U [] (strat_bind u T x) (strat_bind u T y) (VSort VLZero) ->
    VIsDefEqU E U [] x y.

Lemma strat_prop_product E U G A B B' u :
  vlevel_wf U u -> VHasType E U G A (VSort u) ->
  VIsDefEq E U (A :: G) B B' (VSort VLZero) ->
  VIsDefEq E U G (VForallE A B) (VForallE A B') (VSort VLZero).
Proof.
  intros wu ha hb.
  exact (VDF_defeqDF
    (@VDF_sortDF E U G (VLIMax u VLZero) VLZero (conj wu I) I (vlevel_imax_zero u))
    (VDF_forallEDF ha hb)).
Qed.

Lemma strat_generic_form E U G T x y :
  VEnvWF E -> VCtxWF E U G ->
  VIsDefEq E U G x y T ->
  VIsDefEq E U G (strat_generic T x) (strat_generic T y) (VSort VLZero).
Proof.
  intros wf wg h.
  destruct (VIsDefEq_isType wf wg h) as [s ht].
  pose proof (VHasType_forallE ht (VHasType_sort E U (T :: G) VLZero I)) as pred.
  apply (strat_prop_product (VIsDefEq_sort_r wf wg pred) pred).
  exact (@VDF_appDF E U (strat_predicate T :: G) (VBVar 0) (VBVar 0)
    (vlift x) (vlift y) (vlift T) (VSort VLZero)
    (VDF_bvar (VLookupZero (strat_predicate T) G))
    (VIsDefEq_weak (strat_predicate T) (VEnvWF_closed wf) h)).
Qed.

Lemma strat_bind_form E U u T x y :
  VEnvWF E -> vlevel_wf U u ->
  VIsDefEq E U [bottom_at u] x y T ->
  VIsDefEq E U [] (strat_bind u T x) (strat_bind u T y) (VSort VLZero).
Proof.
  intros wf wu h. destruct (bottom_type E U u [] wu) as [s ha].
  pose proof (@strat_cons E U [] _ s I ha) as wg.
  exact (strat_prop_product (@VIsDefEq_sort_r E U [] _ _ _ wf I ha) ha
    (strat_generic_form wf wg h)).
Qed.

(** This is the only implication needed to recover weakening. It does not
    invoke confluence, pattern parameters or injectivity. *)
Theorem strat_generic_sufficient E :
  VEnvWF E -> GenericBottomTest E -> closed_bottom_conservative E.
Proof.
  intros wf test U u x y wu cx cy [T eq].
  exact (test _ _ _ _ _ cx cy (strat_bind_form wf wu eq)).
Qed.

Theorem strat_generic_injective E :
  VEnvWF E -> SortedSortInjectivity E -> SortedPiCancellation E ->
  SortedHeadDisjoint E -> GenericBottomTest E -> DefEqInjectivity E.
Proof.
  intros wf sorts pi apart test.
  apply (proj2 (injectivity_iff_constant wf)).
  exact (conj sorts (conj pi (conj apart
    (closed_to_constant wf (pi_implies_cast_fibers wf pi)
      (strat_generic_sufficient wf test))))).
Qed.

(** Necessity uses the pinned confluence theorem through PatternParamsFor.
    In extra-free environments it is available from DefEqInjectivity. *)
Lemma strat_generic_reflect E U pat G T x y :
  PatternParamsFor E pat -> VCtxWF E U G ->
  SortedEq E U G (strat_generic T x) (strat_generic T y) ->
  VIsDefEqU E U G x y.
Proof.
  intros pp wg [s h].
  pose proof (pp_wf pp) as wf. pose proof (pp_inj pp) as inj.
  destruct (VIsDefEqU_forallE_inv wf inj wg (ex_intro _ _ h)) as [[u pred] [v eq]].
  pose proof (strat_cons wg (VIsDefEq_refl_l pred)) as wg'.
  pose proof (strat_neutral_argument pp wg' eq) as arg.
  exact (proj1 (@defeq_weakN_iff E inj U 1 0 G (strat_predicate T :: G) x y wg'
    (VCtxLiftN_one (strat_predicate T) G)) arg).
Qed.

Theorem strat_generic_necessary E pat :
  PatternParamsFor E pat -> GenericBottomTest E.
Proof.
  intros pp U u T x y cx cy h.
  pose proof (pp_wf pp) as wf. pose proof (pp_inj pp) as inj.
  destruct (@VIsDefEqU_forallE_inv E U [] _ _ _ _ wf inj I (ex_intro _ _ h))
    as [[s dom] [v body]].
  pose proof (@strat_cons E U [] _ s I (VIsDefEq_refl_l dom)) as wg.
  pose proof (strat_generic_reflect pp wg (ex_intro _ _ body)) as arg.
  apply (proj1 (@defeq_weakN_iff E inj U 1 0 [] [bottom_at u] x y wg
    (VCtxLiftN_one (bottom_at u) []))).
  now rewrite (@vclosedN_vliftN_eq x 1 0 cx), (@vclosedN_vliftN_eq y 1 0 cy).
Qed.

Theorem strat_generic_iff E :
  VEnvWF E -> (forall df, ~ venv_defeqs E df) ->
  SortedSortInjectivity E -> SortedHeadDisjoint E ->
  (DefEqInjectivity E <-> ClosedPiTest E /\ GenericBottomTest E).
Proof.
  intros wf none sorts apart. split.
  - intros inj. split.
    + exact (proj1 (proj2 (proj1 (strat_closed_injectivity_iff wf) inj))).
    + exact (strat_generic_necessary (PatternParamsFor_of_no_defeqs wf none inj)).
  - intros [pi test].
    exact (strat_generic_injective wf sorts (strat_test_products wf pi) apart test).
Qed.

Theorem strat_generic_closed_iff E :
  VEnvWF E -> (forall df, ~ venv_defeqs E df) ->
  SortedSortInjectivity E -> SortedHeadDisjoint E ->
  (DefEqInjectivity E <-> guarded_products E /\ GenericBottomTest E).
Proof.
  intros wf none sorts apart. split.
  - intros inj. exact (conj (products_necessary wf inj)
      (strat_generic_necessary (PatternParamsFor_of_no_defeqs wf none inj))).
  - intros [pi test].
    exact (strat_generic_injective wf sorts (products_sufficient wf pi) apart test).
Qed.

Print Assumptions strat_generic_form.
Print Assumptions strat_bind_form.
Print Assumptions strat_generic_sufficient.
Print Assumptions strat_generic_injective.
Print Assumptions strat_generic_necessary.
Print Assumptions strat_generic_iff.
Print Assumptions strat_generic_closed_iff.
