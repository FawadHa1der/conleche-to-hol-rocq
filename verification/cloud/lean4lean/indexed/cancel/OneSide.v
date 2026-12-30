(** Waiting on just one side does not suffice. At any sort label v
    compare a recursor returning Sort v at every constructor with the
    constant function returning Sort v. They agree at an arbitrary
    argument exactly when it exposes a constructor. *)
From Cancel Require Export Field.
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction.
From Reach Require Read Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition inspect v := r (VLSucc (VLSucc v))
    (VLam B (VSort (VLSucc v))) (VLam prop (VSort v)).
Definition fixed v := VLam B (VSort v).
Definition signature v := VForallE B (VSort (VLSucc v)).

Lemma inspect_type U G v : vlevel_wf U v -> VHasType model U G (inspect v) (signature v).
Proof.
  intro w.
  pose proof (@tb model U Focus.known G) as dom.
  pose proof (VHasType_lam dom (VHasType_sort model U _ (VLSucc v) w)) as mot.
  pose proof (@VDF_bvar model U _ _ _ (VLookupZero prop G)) as p.
  pose proof (VHasType_app (tc Focus.known _) p) as cp.
  pose proof (VHasType_lam (VHasType_sort model U G VLZero I)
    (VDF_defeqDF (VDF_symm (VDF_beta (VHasType_sort model U _ (VLSucc v) w) cp))
      (VHasType_sort model U (prop::G) v w))) as minor.
  pose proof (@canonical U G (VLSucc (VLSucc v)) _ _ w mot minor) as fn.
  pose proof (@VDF_bvar model U _ _ _ (VLookupZero B G)) as b.
  exact (VDF_defeqDF (VDF_forallEDF dom
    (VDF_beta (VHasType_sort model U _ (VLSucc v) w) b)) fn).
Qed.

Lemma fixed_type U G v : vlevel_wf U v -> VHasType model U G (fixed v) (signature v).
Proof. intro w. exact (VHasType_lam (tb Focus.known _) (VHasType_sort model U _ v w)). Qed.

Lemma inspect_waits U G v : vlevel_wf U v -> waiting U G (inspect v).
Proof.
  intro w. exists (VLSucc (VLSucc v)), (VLam B (VSort (VLSucc v))), (VLam prop (VSort v)).
  exact (ex_intro _ _ (@inspect_type U G v w)).
Qed.

Lemma inspect_steps v x p : Steps x (VApp C p) -> Steps (VApp (inspect v) x) (VSort v).
Proof.
  intro r. exact (VRTC_tail (VRTC_tail
    (steps_major (VLSucc (VLSucc v)) (VLam B (VSort (VLSucc v))) (VLam prop (VSort v)) r)
    (step_iota (VLSucc (VLSucc v)) (VLam B (VSort (VLSucc v))) (VLam prop (VSort v)) p))
    (step_beta prop (VSort v) p)).
Qed.

Theorem inspect_exact U G v x : VCtxWF model U G -> vlevel_wf U v ->
  VHasType model U G x B ->
  (VIsDefEq model U G (VApp (inspect v) x) (VApp (fixed v) x) (VSort (VLSucc v))
   <-> exists p, Steps x (VApp C p)).
Proof.
  intros wg w tx.
  pose proof (VDF_beta (VHasType_sort model U (B::G) v w) tx) as k.
  split.
  - intro e. destruct (sort_head wg (ex_intro _ _ (VDF_symm (VDF_trans e k)))) as (l&head&_).
    destruct (proj1 (eliminate_wh (VLSucc (VLSucc v)) (VLam B (VSort (VLSucc v)))
      (VLam prop (VSort v)) x (HSort l)) head) as (p&seen&_).
    exists p. now apply steps_tag.
  - intros [p path]. exact (VDF_trans (steps_subject wg (inspect_steps v path)
      (VHasType_app (@inspect_type U G v w) tx)) (VDF_symm k)).
Qed.

Theorem inspect_apart U G v : VCtxWF model U G -> vlevel_wf U v ->
  ~ VIsDefEqU model U G (inspect v) (fixed v).
Proof.
  intros wg w eq. pose proof (fresh (align_eq wg (@inspect_type U G v w) eq)) as h.
  pose proof (strat_cons wg (@tb model U Focus.known G)) as wb.
  pose proof (@VDF_bvar model U _ _ _ (VLookupZero B G)) as b.
  destruct (proj1 (inspect_exact wb w b) h) as [p r]. apply steps_tag in r. inversion r.
Qed.

Lemma probe_agreement U G v : VCtxWF model U G -> vlevel_wf U v ->
  VIsDefEqU model U (prop::G) (probe (inspect v)) (probe (fixed v)).
Proof.
  intros wg w.
  pose proof (VHasType_app (tc Focus.known _) (@VDF_bvar model U _ _ _ (VLookupZero prop G))) as cp.
  exists (VSort (VLSucc v)).
  exact (proj2 (inspect_exact (prop_wf wg) w cp) (ex_intro _ (VBVar 0) VRTC_rfl)).
Qed.

Theorem fixed_never_waits U G v : VCtxWF model U G -> vlevel_wf U v ->
  ~ waiting U G (fixed v).
Proof.
  intros wg w bad. apply (inspect_apart wg w).
  exists (signature v). exact (proj2 (waiting_exact wg (@inspect_type U G v w)
    (@fixed_type U G v w) (@inspect_waits U G v w) bad) (probe_agreement wg w)).
Qed.

Theorem one_side_fails U G : VCtxWF model U G ->
  let x := r Read.u4 Read.motive0 Read.minor0 in
  let y := VLam B (VSort Read.u2) in
  let T := VForallE B (VSort Read.u3) in
  VHasType model U G x T /\ VHasType model U G y T /\
  waiting U G x /\ ~ waiting U G y /\
  VIsDefEqU model U (prop::G) (probe x) (probe y) /\ ~ VIsDefEqU model U G x y.
Proof.
  intro wg.
  exact (conj (@inspect_type U G Read.u2 I) (conj (@fixed_type U G Read.u2 I)
    (conj (@inspect_waits U G Read.u2 I) (conj (@fixed_never_waits U G Read.u2 wg I)
      (conj (@probe_agreement U G Read.u2 wg I) (@inspect_apart U G Read.u2 wg I)))))).
Qed.

Theorem inspect_lambda U u v y : vlevel_wf U u -> vlevel_wf U v ->
  VHasType model U [] y (signature v) -> waiting U [] y ->
  VIsDefEqU model U [] (VLam (bottom_at u) (inspect v)) (VLam (bottom_at u) y) ->
  VIsDefEq model U [] (inspect v) y (signature v).
Proof.
  intros w s h k. apply (waiting_lambda w (@inspect_type U [] v s) h (@inspect_waits U [] v s) k).
  left. exact (vis_steps (inspect_steps v (x:=VApp C (VBVar 0)) VRTC_rfl) (vis_sort _ _ v)).
Qed.

(** A genuinely dependent instance. Eta puts the explicit section
    into the waiting class. The major of the outer recursor is a
    constructor in the probe and a fresh variable in the target. *)
Theorem section_waits U G : waiting U G section_term.
Proof.
  exists Read.u3, family, method.
  exact (ex_intro _ _ (VDF_eta (@canonical U G Read.u3 family method I
    (family_type U G) (method_type U G)))).
Qed.

Theorem section_lambda U u y : vlevel_wf U u ->
  VHasType model U [] y Read.target -> waiting U [] y ->
  VIsDefEqU model U [] (VLam (bottom_at u) section_term) (VLam (bottom_at u) y) ->
  VIsDefEq model U [] section_term y Read.target.
Proof.
  intros w h k. apply (waiting_lambda w (section_type U) h (section_waits U []) k).
  left.
  apply (vis_steps (p:=VSort Read.u1)); [|apply vis_sort].
  exact (VRTC_head (step_beta B (project (VBVar 0)) (VApp C (VBVar 0)))
    (project_steps (x:=VApp C (VBVar 0)) VRTC_rfl)).
Qed.

Print Assumptions inspect_type.
Print Assumptions fixed_type.
Print Assumptions inspect_waits.
Print Assumptions inspect_steps.
Print Assumptions inspect_exact.
Print Assumptions inspect_apart.
Print Assumptions probe_agreement.
Print Assumptions fixed_never_waits.
Print Assumptions one_side_fails.
Print Assumptions inspect_lambda.
Print Assumptions section_waits.
Print Assumptions section_lambda.
