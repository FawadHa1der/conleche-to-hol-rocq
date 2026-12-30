(** Even a raw proposal x with no known typing at Π b, M b can have a
    well-typed observation at C p. Test exactly when the observation
    extends to an eliminator, and identify the resulting section. *)
From Cancel Require Export Projector OneSide.
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction.
From Reach Require Retract Focus Read.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition field_type m := VApp (vlift m) (VApp C (VBVar 0)).
Definition local_check U G m x :=
  VHasType model U (prop::G) (probe x) (field_type m).
Definition agrees U G x y := VIsDefEqU model U (prop::G) (probe x) (probe y).

Section Local.
Context {U : nat} {G : list VExpr} {u : VLevel} {m : VExpr}.
Context (wg : VCtxWF model U G) (w : vlevel_wf U u) (tm : VHasType model U G m (motive u)).

Lemma restrict_check x : VHasType model U G x (sections m) -> local_check U G m x.
Proof.
  intro tx. pose proof (restrict_type tx) as h.
  change (VHasType model U G (VLam prop (probe x)) (VForallE prop (field_type m))) in h.
  pose proof (@fresh U G prop (field_type m) _ _ h) as a.
  pose proof (VRTC_tail VRTC_rfl
    (step_beta prop (vliftN 1 1 (probe x)) (VBVar 0))) as step.
  unfold vinst0 in step. rewrite vinst_vliftN_bvar0 in step.
  exact (VIsDefEq_refl_r (steps_subject (prop_wf wg) step a)).
Qed.

Lemma local_extend x : local_check U G m x ->
  VHasType model U G (extend u m x) (sections m).
Proof.
  intro ok. exact (canonical w tm (VHasType_lam (VHasType_sort model U G VLZero I) ok)).
Qed.

Theorem extension_iff x :
  VHasType model U G (extend u m x) (sections m) <-> local_check U G m x.
Proof.
  split; [|exact (local_extend (x:=x))]. intro ty.
  exact (VIsDefEq_refl_r (steps_subject (prop_wf wg) (@extend_steps u m x)
    (restrict_check ty))).
Qed.

Theorem local_exact x : local_check U G m x <->
  exists y, VHasType model U G y (sections m) /\ agrees U G x y.
Proof.
  split.
  - intro ok. pose proof (local_extend ok) as ty.
    exists (extend u m x). split; [exact ty|].
    exact (ex_intro _ _ (VDF_symm (steps_subject (prop_wf wg)
      (@extend_steps u m x) (restrict_check ty)))).
  - intros (y&ty&e).
    exact (VIsDefEq_refl_r (align_eq (prop_wf wg) (restrict_check ty)
      (VIsDefEqU_symm e))).
Qed.

Theorem local_unique x y : VHasType model U G y (sections m) ->
  waiting U G y -> agrees U G x y ->
  VIsDefEq model U G (extend u m x) y (sections m).
Proof.
  intros ty wait eq.
  pose proof (proj2 (local_exact x) (ex_intro _ y (conj ty eq))) as ok.
  pose proof (local_extend ok) as h.
  assert (wr : waiting U G (extend u m x)).
  { exists u,m,(restrict x),(sections m). exact h. }
  apply (proj2 (waiting_exact wg h ty wr wait)).
  exact (ex_intro _ _ (VDF_trans (steps_subject (prop_wf wg)
    (@extend_steps u m x) (restrict_check h)) (align_eq (prop_wf wg) ok eq))).
Qed.
End Local.

Print Assumptions restrict_check.
Print Assumptions local_extend.
Print Assumptions extension_iff.
Print Assumptions local_exact.
Print Assumptions local_unique.

(** Instantiation at the precise checker input. The repair is computed
    from the submitted value and the requested family. *)
Definition repaired := extend Read.u3 family Read.value.

Lemma target_cast U G :
  VIsDefEq model U G (sections family) Read.target (VSort (VLIMax Read.u1 Read.u3)).
Proof.
  exact (VDF_forallEDF (@tb model U Focus.known G)
    (family_beta (@VDF_bvar model U _ _ _ (VLookupZero B G)))).
Qed.

Lemma section_at U G : VHasType model U G section_term (sections family).
Proof.
  exact (VDF_defeqDF (VDF_symm (target_cast U G))
    (VIsDefEq_weak0 G (VEnvWF_closed Retract.wf) (section_type U))).
Qed.

Lemma submitted_agrees U G : VCtxWF model U G -> agrees U G Read.value section_term.
Proof.
  intro wg.
  exact (ex_intro _ _ (VDF_symm (constructor_agreement (prop_wf wg)
    (@VDF_bvar model U _ _ _ (VLookupZero prop G))))).
Qed.

Theorem submitted_repair U G : VCtxWF model U G ->
  ~ VHasType model U G Read.value Read.target /\
  local_check U G family Read.value /\
  VIsDefEq model U G repaired section_term Read.target.
Proof.
  intro wg. split; [exact (value_stuck wg)|].
  pose proof (submitted_agrees wg) as eq. split.
  - exact (proj2 (@local_exact U G Read.u3 family wg I (family_type U G) Read.value)
      (ex_intro _ section_term (conj (section_at U G) eq))).
  - exact (VDF_defeqDF (target_cast U G) (@local_unique U G Read.u3 family wg I
      (family_type U G) Read.value section_term (section_at U G) (section_waits U G) eq)).
Qed.

Theorem unique_repair U G y : VCtxWF model U G ->
  VHasType model U G y Read.target -> waiting U G y ->
  agrees U G Read.value y -> VIsDefEq model U G repaired y Read.target.
Proof.
  intros wg ty wait eq.
  exact (VDF_defeqDF (target_cast U G) (@local_unique U G Read.u3 family wg I
    (family_type U G) Read.value y (VDF_defeqDF (VDF_symm (target_cast U G)) ty) wait eq)).
Qed.

Print Assumptions target_cast.
Print Assumptions section_at.
Print Assumptions submitted_agrees.
Print Assumptions submitted_repair.
Print Assumptions unique_repair.
