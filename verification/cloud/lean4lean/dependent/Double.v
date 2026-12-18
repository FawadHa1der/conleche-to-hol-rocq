(** Distinguish equality of interpreted products from judgmental equality.
    The original continuation observer is conservative and reflects
    definitional equality, including equality at a dependent fibre.
    Its universe level need not agree with that of the original product. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence InjectivityPreservation.
From Joint Require Import Continuation StratChain Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma predicate_eq {E U G A B} :
  SortedEq E U G A B -> SortedEq E U G (predicates A) (predicates B).
Proof.
  intros [u h]. eexists. exact (VDF_forallEDF h (VHasType_sort E U (A :: G) VLZero I)).
Qed.

Lemma predicate_cancel {E U G A B} :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  VIsDefEqU E U G (predicates A) (predicates B) ->
  SortedEq E U G A B.
Proof. intros wf inj wg eq. exact (proj1 (VIsDefEqU_forallE_inv wf inj wg eq)). Qed.

Theorem double_iff {E U G} A B C D :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  (VIsDefEqU E U G (observe A B) (observe C D) <->
   SortedEq E U G A C /\ SortedEq E U (A :: G) B D).
Proof.
  intros wf inj wg. split.
  - intro eq. destruct (VIsDefEqU_forallE_inv wf inj wg eq) as [[s ac] [t h]].
    pose proof (strat_cons wg (VIsDefEq_refl_l ac)) as w.
    destruct (predicate_cancel wf inj w (ex_intro _ _ h)) as [u k].
    exact (conj (ex_intro _ s ac) (predicate_cancel wf inj w (ex_intro _ _ k))).
  - intros [[s ac] bd]. destruct (predicate_eq (predicate_eq bd)) as [t h].
    eexists. exact (VDF_forallEDF ac h).
Qed.

Theorem double_pure {E U G} A B C D :
  VEnvPureWF E -> VCtxWF E U G ->
  (VIsDefEqU E U G (observe A B) (observe C D) <->
   VIsDefEqU E U G (VForallE A B) (VForallE C D)).
Proof.
  intros p wg. pose proof (VEnvPureWF_wf p) as wf. pose proof (pure_injectivity p) as inj.
  rewrite (double_iff A B C D wf inj wg).
  split; [intros [[u ha] [v hb]]; eexists; exact (VDF_forallEDF ha hb)|].
  exact (VIsDefEqU_forallE_inv wf inj wg).
Qed.

Print Assumptions predicate_eq.
Print Assumptions predicate_cancel.
Print Assumptions double_iff.
Print Assumptions double_pure.
