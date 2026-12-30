(** A one-sided domain of completeness. Only the left term needs
    a finite observation. Its peer can have completely different syntax,
    including unrestricted uses of the eliminator. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction StrengthClosed StratReduction.
From Cancel Require Export TreeRules Heads.
From Reach Require Retract Gap Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive Visible (U : nat) : list VExpr -> VExpr -> Prop :=
| vis_steps G x p : Steps x p -> Visible U G p -> Visible U G x
| vis_proof G x P : VHasType model U G P prop ->
    VHasType model U G x P -> Visible U G x
| vis_sort G u : Visible U G (VSort u)
| vis_box G : Visible U G B
| vis_tag G p : Visible U G p -> Visible U G (VApp C p)
| vis_pi G A D : Visible U G A -> Visible U (A::G) D -> Visible U G (VForallE A D)
| vis_lam G A b : Visible U (A::G) b -> Visible U G (VLam A b).

Lemma pi_head U G A D y : VCtxWF model U G ->
  VIsDefEqU model U G (VForallE A D) y ->
  exists X Y, Steps y (VForallE X Y) /\
    SortedEq model U G A X /\ SortedEq model U (A::G) D Y.
Proof.
  intros wg h. pose (W := {| arity := U; target := G; values := []; site_wf := wg |}).
  destruct (@observe_sorted W _ _ (strat_cast_pi Retract.wf sorted_sorts sorted_pi wg h))
    as [fwd _]. destruct (fwd _ _ (wh_pi A D)) as (X&Y&head&pair).
  exists X,Y. split; [apply steps_pi; exact head|exact pair].
Qed.

Lemma lam_body U G A b y : VCtxWF model U G ->
  VIsDefEqU model U G (VLam A b) y ->
  VCtxWF model U (A::G) /\ VIsDefEqU model U (A::G) b (eta_tail y).
Proof.
  intros wg [T eq]. destruct (small_lambda wg (VIsDefEq_refl_l eq)) as (u&D&a&body&s&d).
  pose proof (VDF_defeqDF (VDF_symm d) eq) as e.
  pose proof (VIsDefEq_refl_r e) as ty.
  split; [exact (strat_cons wg a)|]. exists D.
  exact (apply_at_fresh (VEnvWF_closed Retract.wf)
    (VDF_trans e (VDF_symm (VDF_eta ty))) body (eta_typed ty)).
Qed.

Theorem compare_visible U G x : Visible U G x -> VCtxWF model U G ->
  forall y, VIsDefEqU model U G x y -> Compare U G x y.
Proof.
  induction 1 as [G x p r _ ih|G x P hp hx|G u|G|G p _ ih|G A D _ ih _ jh|G A b _ ih];
    intros wg y eq.
  - destruct eq as [T e]. pose proof (steps_subject wg r (VIsDefEq_refl_l e)) as d.
    exact (compare_steps r VRTC_rfl (ih wg y (ex_intro _ _ (VDF_trans (VDF_symm d) e)))).
  - exact (c_proof hp hx (VIsDefEq_refl_r (align_eq wg hx eq))).
  - destruct (sort_head wg eq) as (v&h&levels).
    destruct (wh_steps h) as (z&s&k). change (z = VSort v) in k. subst z.
    exact (compare_steps VRTC_rfl s (@c_sort U G u v levels)).
  - destruct (wh_steps (box_head wg eq)) as (z&s&k). change (z = B) in k. subst z.
    exact (compare_steps VRTC_rfl s (compare_B wg)).
  - destruct (tag_head wg eq) as (q&h&pq).
    exact (compare_steps VRTC_rfl (proj1 (steps_tag _ _) h)
      (compare_tag wg (ih wg q (ex_intro _ _ pq)))).
  - destruct (pi_head wg eq) as (X&Y&s&[u dom]&[v cod]).
    pose proof (strat_cons wg (VIsDefEq_refl_l dom)) as w.
    refine (compare_steps VRTC_rfl s (@c_pi U G A D X Y (ex_intro _ _ dom) (ex_intro _ _ cod) _ _)).
    + exact (ih wg _ (ex_intro _ _ dom)).
    + exact (jh w _ (ex_intro _ _ cod)).
  - destruct (lam_body wg eq) as [w e]. apply c_eta_l. exact (ih w _ e).
Qed.

Theorem visible_cut U r G H x y T : VCtxLift' r G H ->
  VCtxWF model U G -> VCtxWF model U H ->
  VHasType model U G x T -> VHasType model U G y T ->
  Visible U H (vlift' r x) ->
  VIsDefEqU model U H (vlift' r x) (vlift' r y) ->
  VIsDefEq model U G x y T.
Proof. intros w wg wh tx ty v eq. exact (transport w wg wh tx ty (compare_visible v wh eq)). Qed.

Theorem visible_lambda U u T x y :
  vlevel_wf U u -> VHasType model U [] x T -> VHasType model U [] y T ->
  Visible U [bottom_at u] x ->
  VIsDefEqU model U [] (VLam (bottom_at u) x) (VLam (bottom_at u) y) ->
  VIsDefEq model U [] x y T.
Proof.
  intros w tx ty v eq.
  destruct (@lambda_reflect model U [] (bottom_at u) x y Retract.wf
    (pi_implies_cast_fibers Retract.wf sorted_pi) I eq) as [wg h].
  exact (compare_lambda w tx ty (compare_visible v wg h)).
Qed.

Print Assumptions pi_head.
Print Assumptions lam_body.
Print Assumptions compare_visible.
Print Assumptions visible_cut.
Print Assumptions visible_lambda.
