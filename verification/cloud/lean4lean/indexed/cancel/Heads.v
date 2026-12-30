(** Head observations in the identity substitution. The constructor
    carries a judgmental equality of fields, even if its peer needs
    arbitrarily many beta and iota steps to exhibit the field. *)
From Cancel Require Export Compute.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma observe_term W x y T : eqw W x y T -> Mem W T x y.
Proof.
  intro h. pose proof (proj1 (interpret_strong
    (VIsDefEq_strong Retract.wf (site_wf W) h) good_identity)) as R.
  now rewrite !vsubst_id_eq in R.
Qed.

Lemma box_code_head W y : sortG W 1 B y -> Wh y HB.
Proof.
  rewrite sortG_iff. intros [R [_ [code [_ [back [stuck seen]]]]]].
  inversion code; subst; try assumption.
  - exfalso. exact (proj2 stuck H HB wh_B).
  - match goal with
    | w : Wh y (HSort ?u) |- _ =>
      destruct (proj2 (seen (evaluates W u)) (ex_intro _ u (conj w eq_refl)))
        as [v [impossible _]]; inversion impossible
    end.
  - match goal with
    | w : Wh y (HPi _ _) |- _ =>
      destruct (back _ _ w) as [P [Q [impossible _]]]; inversion impossible
    end.
Qed.

Theorem box_head U G y : VCtxWF model U G -> VIsDefEqU model U G B y -> Wh y HB.
Proof.
  intros wg eq. pose (W := {| arity := U; target := G; values := []; site_wf := wg |}).
  apply (@box_code_head W). apply (mem_sort (VLSucc VLZero)).
  apply observe_term. exact (align_eq wg (tb Focus.known _) eq).
Qed.

Theorem tag_head U G p y : VCtxWF model U G ->
  VIsDefEqU model U G (VApp C p) y ->
  exists q, Wh y (HTag q) /\ VIsDefEq model U G p q prop.
Proof.
  intros wg [T h]. pose (W := {| arity := U; target := G; values := []; site_wf := wg |}).
  destruct (VHasType_app_inv Retract.wf wg (VIsDefEq_refl_l h)) as [A [D [hc hp]]].
  pose proof (argument wg hc hp (tc Focus.known _)) as tp.
  pose proof (align_eq wg (VHasType_app (tc Focus.known _) tp) (ex_intro _ _ h)) as eq.
  pose proof (@observe_term W _ _ B eq) as M. apply (mem_ext box_code) in M.
  assert (seen : Wh (VApp C p) (HTag p)) by repeat constructor.
  destruct M as [[_ [empty _]]|[a [q [[wa _] [[wq _] [_ e]]]]]].
  - contradiction (empty _ seen).
  - pose proof (wh_unique seen wa) as same. inversion same; subst.
    exists q. exact (conj wq e).
Qed.

Theorem sort_head U G u y : VCtxWF model U G ->
  VIsDefEqU model U G (VSort u) y ->
  exists v, Wh y (HSort v) /\ vlevel_equiv u v.
Proof.
  intros wg [T h].
  pose proof (align_eq wg (VHasType_sort model U G u (VIsDefEq_sort_inv_l h))
    (ex_intro _ _ h)) as eq.
  assert (all : forall ls, exists v, Wh y (HSort v) /\
    vlevel_eval ls v = vlevel_eval ls u).
  { intro ls. pose (W := {| arity := U; target := G; values := ls; site_wf := wg |}).
    destruct (@observe_sorted W _ _ (ex_intro _ _ eq)) as [_ [_ [_ seen]]].
    exact (proj1 (seen (vlevel_eval ls u)) (ex_intro _ u (conj (wh_sort u) eq_refl))). }
  destruct (all []) as [v [w _]]. exists v. split; [exact w|].
  intro ls. destruct (all ls) as [a [wa e]].
  pose proof (wh_unique w wa) as same. inversion same; subst. symmetry. exact e.
Qed.

Print Assumptions observe_term.
Print Assumptions box_code_head.
Print Assumptions box_head.
Print Assumptions tag_head.
Print Assumptions sort_head.
