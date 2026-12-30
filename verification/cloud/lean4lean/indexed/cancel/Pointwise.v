(** EXACT input-by-input classification. Observational agreement with
    a genuine dependent section, and the claimed typing of the constant
    function's output, are each equivalent to finite constructor exposure.
    No normalization or closed canonicity is assumed. *)
From Cancel Require Export Example.
From Reach Require Read Focus Retract.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition good x := VApp section_term x.
Definition candidate x := VApp Read.value x.

Lemma good_at U G x : VHasType model U G x B ->
  VHasType model U G (good x) (Read.observe x).
Proof.
  intro hx. pose proof (VHasType_app
    (VIsDefEq_weak0 G (VEnvWF_closed Retract.wf) (section_type U)) hx) as h.
  change (VHasType model U G (good x) (Read.observe (vliftN 0 0 x))) in h.
  now rewrite vliftN_zero in h.
Qed.

Lemma candidate_at U G x : VHasType model U G x B ->
  VIsDefEq model U G (candidate x) (VSort Read.u1) (VSort Read.u2).
Proof. intro h. exact (VDF_beta (VHasType_sort model U (B::G) Read.u1 I) h). Qed.

Lemma good_compute U G x p : VCtxWF model U G -> VHasType model U G x B ->
  Steps x (VApp C p) -> VIsDefEq model U G (good x) (VSort Read.u1) (Read.observe x).
Proof.
  intros wg hx s. pose proof (VDF_beta (project_type (@VDF_bvar model U _ _ _ (VLookupZero B G))) hx) as e.
  change (VIsDefEq model U G (good x) (project (vliftN 0 0 x))
    (Read.observe (vliftN 0 0 x))) in e. rewrite vliftN_zero in e.
  exact (VDF_trans e (steps_subject wg (project_steps s) (project_type hx))).
Qed.

Theorem candidate_exact U G x : VCtxWF model U G -> VHasType model U G x B ->
  (VHasType model U G (candidate x) (Read.observe x) <-> exists p, Steps x (VApp C p)).
Proof.
  intros wg hx. split.
  - intro h. destruct (align_type wg h (VIsDefEq_refl_l (candidate_at hx))) as [v eq].
    exact (observation wg (ex_intro _ _ eq)).
  - intros [p s]. pose proof (VIsDefEq_refl_r (good_compute wg hx s)) as h.
    exact (VIsDefEq_refl_r (align_eq wg h (ex_intro _ _ (VDF_symm (candidate_at hx))))).
Qed.

Theorem agreement_exact U G x : VCtxWF model U G -> VHasType model U G x B ->
  (VIsDefEqU model U G (good x) (candidate x) <-> exists p, Steps x (VApp C p)).
Proof.
  intros wg hx. split.
  - intro h. apply (proj1 (candidate_exact wg hx)).
    exact (VIsDefEq_refl_r (align_eq wg (good_at hx) h)).
  - intros [p s]. exists (Read.observe x).
    pose proof (good_compute wg hx s) as e.
    exact (VDF_trans e (align_eq wg (VIsDefEq_refl_r e)
      (ex_intro _ _ (VDF_symm (candidate_at hx))))).
Qed.

Theorem generic_test U G i : VCtxWF model U G -> VLookup G i B ->
  ~ VIsDefEqU model U G (good (VBVar i)) (candidate (VBVar i)).
Proof.
  intros wg lookup e.
  destruct (proj1 (agreement_exact wg (VDF_bvar lookup)) e) as [p s].
  apply steps_tag in s. inversion s.
Qed.

(** The closed testing question is now precisely closed canonicity for B. *)
Theorem closed_testing U :
  (forall x, VHasType model U [] x B -> VIsDefEqU model U [] (good x) (candidate x)) <->
  (forall x, VHasType model U [] x B -> exists p, Steps x (VApp C p)).
Proof.
  split; intros h x t; apply (@agreement_exact U [] x I t); exact (h x t).
Qed.

Print Assumptions good_at.
Print Assumptions candidate_at.
Print Assumptions good_compute.
Print Assumptions candidate_exact.
Print Assumptions agreement_exact.
Print Assumptions generic_test.
Print Assumptions closed_testing.
