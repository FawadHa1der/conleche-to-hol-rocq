(** The family of domain predicates need not be represented canonically.
    Uniqueness of universe ranks aligns arbitrary codes, then coherence
    identifies the corresponding predicates at each future context. *)
From Joint Require Export EquationsNorm SepCoherence.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma strat_shift_type {U G A u} (D : list VExpr) :
  has U G A (VSort u) -> has U (D ++ G) (Shift D A) (VSort u).
Proof.
  intro ha. exact (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) ha
    (@VCtxLiftN_zero (length D) D G eq_refl)).
Qed.

Lemma karg_member {U G A u R x} :
  SortedPiCancellation venv_empty -> wf U G -> has U G A (VSort u) ->
  (forall D, wf U (D ++ G) -> Dec U (D ++ G) (Shift D A) (height U u) (R D)) ->
  KArg U G R x -> Member U G A x.
Proof.
  intros pi wg ha dec arg D wd v S hA code.
  pose proof (strat_shift_type D ha) as lifted.
  pose proof (strat_empty_sort_unique wd hA lifted (repeat 1 U)) as h.
  change (height U v = height U u) in h. rewrite h in code.
  exact (proj1 (dec_unique pi wd (ex_intro _ u lifted) (dec D wd) code _) (arg D wd)).
Qed.

Lemma member_karg {U G A u R x} :
  has U G A (VSort u) ->
  (forall D, wf U (D ++ G) -> Dec U (D ++ G) (Shift D A) (height U u) (R D)) ->
  Member U G A x -> KArg U G R x.
Proof. intros ha dec mem D wd. exact (mem D wd u _ (strat_shift_type D ha) (dec D wd)). Qed.

Print Assumptions karg_member.
Print Assumptions member_karg.
