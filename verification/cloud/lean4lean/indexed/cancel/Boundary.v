(** The very probe used in ordinary admission is an exact test for
    constructor computation. This is independent of the open fourth field. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction.
From Cancel Require Export Visible Residual.
From Reach Require Read Focus Retract Header Gap Probe.
From Joint Require MotiveDeclHistory.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem observation U G x u :
  VCtxWF model U G -> VIsDefEqU model U G (Read.observe x) (VSort u) ->
  exists p, Steps x (VApp C p).
Proof.
  intros wg [T e].
  destruct (sort_head wg (ex_intro _ T (VDF_symm e))) as (v&h&_).
  destruct (proj1 (eliminate_wh Read.u4 Read.motive0 Read.minor0 x (HSort v)) h)
    as (p&head&_).
  exists p. now apply steps_tag.
Qed.

Theorem constructor_iff G x :
  VCtxWF model 0 G -> VHasType model 0 G x B ->
  (VIsDefEq model 0 G x (Retract.wrap x) B <-> exists p, Steps x (VApp C p)).
Proof.
  intros wg tx. split.
  - intro e. exact (observation wg (ex_intro _ _ (Retract.observable wg tx e))).
  - intros [p s]. apply (proj2 (Retract.fixed wg tx)). exists p.
    exact (subject_wh wg tx (proj2 (steps_tag x p) s)).
Qed.

Theorem exact_observation G x :
  VCtxWF model 0 G -> VHasType model 0 G x B ->
  (VIsDefEq model 0 G (Read.observe x) (VSort Read.u2) (VSort Read.u3) <->
   VIsDefEq model 0 G x (Retract.wrap x) B).
Proof.
  intros wg tx. split; [|exact (Retract.observable wg tx)].
  intro h. apply (proj2 (constructor_iff wg tx)).
  exact (observation wg (ex_intro _ _ h)).
Qed.

Theorem any_sort G x :
  VCtxWF model 0 G -> VHasType model 0 G x B ->
  ((exists u, VIsDefEqU model 0 G (Read.observe x) (VSort u)) <->
   exists p, Steps x (VApp C p)).
Proof.
  intros wg tx. split.
  - intros [u h]. exact (observation wg h).
  - intro h. exists Read.u2, (VSort Read.u3).
    exact (Retract.observable wg tx (proj2 (constructor_iff wg tx) h)).
Qed.

(** An independent syntactic proof of failure at a generic variable.
    No assignment of graphs and no canonicity principle is needed. *)
Theorem variable_stuck U G i u : VCtxWF model U G ->
  ~ VIsDefEqU model U G (Read.observe (VBVar i)) (VSort u).
Proof.
  intros wg h. destruct (observation wg h) as [p s].
  apply steps_tag in s. inversion s.
Qed.

Theorem products_stuck U G : VCtxWF model U G ->
  ~ VIsDefEqU model U G Focus.inferred Read.target.
Proof.
  intros wg e. destruct (product_cancellation wg e) as [[u dom] [v cod]].
  exact (variable_stuck (strat_cons wg (VIsDefEq_refl_l dom))
    (ex_intro _ (VSort v) (VDF_symm cod))).
Qed.

Theorem value_stuck U G : VCtxWF model U G ->
  ~ VHasType model U G Read.value Read.target.
Proof.
  intros wg ty.
  assert (h : VHasType model U G Read.value Focus.inferred)
    by exact (VHasType_lam (tb Focus.known _) (VHasType_sort model U _ Read.u1 I)).
  destruct (align_type wg h ty) as [u eq].
  exact (products_stuck wg (ex_intro _ _ eq)).
Qed.

Theorem failure : ~ MotiveDeclHistory.realizable Probe.output.
Proof. intro ok. exact (@value_stuck 0 [] I (Read.necessary ok)). Qed.

(** An infinite family of computations on which the one-sided theorem applies.
    The argument may contain arbitrary beta and iota redexes. *)
Lemma vis_observe U G x p : Steps x (VApp C p) -> Visible U G (Read.observe x).
Proof.
  intro s. apply (vis_steps (p:=VSort Read.u2)); [|constructor].
  exact (VRTC_tail (VRTC_tail (steps_major Read.u4 Read.motive0 Read.minor0 s)
    (step_iota Read.u4 Read.motive0 Read.minor0 p)) (step_beta prop (VSort Read.u2) p)).
Qed.

Theorem cancel_observe U u x p y T : vlevel_wf U u ->
  VHasType model U [] (Read.observe x) T -> VHasType model U [] y T ->
  Steps x (VApp C p) ->
  VIsDefEqU model U [] (VLam (bottom_at u) (Read.observe x)) (VLam (bottom_at u) y) ->
  VIsDefEq model U [] (Read.observe x) y T.
Proof. intros w tx ty s. exact (visible_lambda w tx ty (vis_observe _ _ s)). Qed.

Print Assumptions observation.
Print Assumptions constructor_iff.
Print Assumptions exact_observation.
Print Assumptions any_sort.
Print Assumptions variable_stuck.
Print Assumptions products_stuck.
Print Assumptions value_stuck.
Print Assumptions failure.
Print Assumptions vis_observe.
Print Assumptions cancel_observe.
