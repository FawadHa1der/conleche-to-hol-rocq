(** A single closed proposition classifies an entire dependent judgment.
    The input is raw syntax. Neither endpoint is assumed to be typable.

        classify Γ T x = Π Γ, Π P : (T → Prop), P x

    The test is equality of propositions in Sort 0, never equality of
    proofs. Universe parameters remain symbolic. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StratChain StratClosed StratGeneric StratNeutral
  EmptyKernel Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation wf := VEnvWF_empty.
Local Abbreviation inj := empty_injectivity.

Definition classify (G : list VExpr) (T x : VExpr) :=
  strat_abstract G (strat_generic T x).

Lemma predicate_witness {U G T x v} :
  VCtxWF E U G -> VHasType E U G (strat_generic T x) (VSort v) ->
  VHasType E U G x T.
Proof.
  intros wg h.
  destruct (VHasType_forallE_inv wf h) as [pred [u body]].
  pose (P := strat_predicate T).
  assert (wp : VCtxWF E U (P :: G)) by exact (conj wg pred).
  destruct (VHasType_app_inv wf wp body) as [A [B [hp hx]]].
  pose proof (@VHasType_bvar E U (P :: G) 0 _ (VLookupZero P G)) as var.
  pose proof (empty_unique wp hp var) as same.
  destruct same as [w eq].
  destruct (@VIsDefEqU_forallE_inv E U (P :: G) A B (vlift T) (VSort VLZero)
    wf inj wp (ex_intro _ _ eq)) as [[s dom] _].
  exact (proj1 (@VHasType_weakN_iff E U 1 0 G (P :: G) x T wf inj wp
    (VCtxLiftN_one P G)) (VDF_defeqDF dom hx)).
Qed.

Lemma generic_typed {U G T x y} :
  VCtxWF E U G ->
  SortedEq E U G (strat_generic T x) (strat_generic T y) ->
  VIsDefEq E U G x y T.
Proof.
  intros wg [v h].
  exact (empty_align wg (predicate_witness wg (VIsDefEq_refl_l h))
    (strat_generic_reflect (PatternParamsFor_empty inj) wg (ex_intro _ v h))).
Qed.

Theorem classify_exact U G T x y :
  VIsDefEq E U [] (classify G T x) (classify G T y) (VSort VLZero) <->
  VCtxWF E U G /\ VIsDefEq E U G x y T.
Proof.
  split.
  - intro h.
    destruct (@strat_open E U G (strat_generic T x) (strat_generic T y)
      wf SepCancel.empty_sorted_pi (ex_intro _ VLZero h)) as [wg eq].
    exact (conj wg (generic_typed wg eq)).
  - intros [wg eq].
    exact (strat_abstract_prop wf wg (strat_generic_form wf wg eq)).
Qed.

Corollary classify_self U G T x :
  VHasType E U [] (classify G T x) (VSort VLZero) <->
  VCtxWF E U G /\ VHasType E U G x T.
Proof. exact (classify_exact U G T x x). Qed.

Print Assumptions predicate_witness.
Print Assumptions generic_typed.
Print Assumptions classify_exact.
Print Assumptions classify_self.
