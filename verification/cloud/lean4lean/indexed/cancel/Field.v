(** A fresh field is a complete test for two recursors waiting for a
    major. They may have different motives, levels and minor premises.
    Sharing a type already identifies the motives up to conversion. *)
From Cancel Require Export Motive ProbeCut.
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction StrengthClosed.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition probe x := VApp (vlift x) (VApp C (VBVar 0)).

Lemma probe_eq U G x y D :
  VIsDefEq model U G x y (VForallE B D) ->
  VIsDefEqU model U (prop :: G) (probe x) (probe y).
Proof.
  intro h.
  pose proof (VHasType_app (tc Focus.known _) (@VDF_bvar model U _ _ _
    (VLookupZero prop G))) as tagged.
  exact (ex_intro _ _ (VDF_appDF (VIsDefEq_weak prop (VEnvWF_closed Retract.wf) h) tagged)).
Qed.

Lemma probe_iota u m f : Steps (probe (r u m f)) (eta_tail f).
Proof.
  exact (VRTC_tail VRTC_rfl (step_iota u (vlift m) (vlift f) (VBVar 0))).
Qed.

Lemma prop_wf U G : VCtxWF model U G -> VCtxWF model U (prop :: G).
Proof. intro wg. exact (strat_cons wg (VHasType_sort model U G VLZero I)). Qed.

Lemma probe_minor U G u v m n f g T :
  VCtxWF model U G -> VHasType model U G (r u m f) T ->
  VHasType model U G (r v n g) T ->
  VIsDefEqU model U (prop::G) (probe (r u m f)) (probe (r v n g)) ->
  VIsDefEq model U G f g (vinst0 minor m).
Proof.
  intros wg l h [Q eq]. pose proof (prop_wf wg) as w.
  destruct (motives wg l h) as (_&_&_&_&_&_&tf&tg).
  pose proof (steps_subject w (probe_iota u m f) (VIsDefEq_refl_l eq)) as a.
  pose proof (steps_subject w (probe_iota v n g) (VIsDefEq_refl_r eq)) as b.
  exact (reflect_fresh wg tf tg (align_eq w (eta_typed tf)
    (ex_intro _ _ (VDF_trans (VDF_symm a) (VDF_trans eq b))))).
Qed.

Theorem probe_exact U G u v m n f g T :
  VCtxWF model U G -> VHasType model U G (r u m f) T ->
  VHasType model U G (r v n g) T ->
  (VIsDefEq model U G (r u m f) (r v n g) T <->
   VIsDefEqU model U (prop::G) (probe (r u m f)) (probe (r v n g))).
Proof.
  intros wg l h. split.
  - intro eq. destruct (inputs wg l) as (wu&tm&tf).
    exact (probe_eq (align_eq wg (canonical wu tm tf) (ex_intro _ _ eq))).
  - intro test. exact (rebuild_rec wg l h (probe_minor wg l h test)).
Qed.

Theorem minor_exact U G u v m n f g T :
  VCtxWF model U G -> VHasType model U G (r u m f) T ->
  VHasType model U G (r v n g) T ->
  (VIsDefEq model U G (r u m f) (r v n g) T <->
   VIsDefEq model U G f g (vinst0 minor m)).
Proof.
  intros wg l h. split; [|exact (rebuild_rec wg l h)].
  intro eq. exact (probe_minor wg l h (proj1 (probe_exact wg l h) eq)).
Qed.

Print Assumptions probe_eq.
Print Assumptions probe_iota.
Print Assumptions prop_wf.
Print Assumptions probe_minor.
Print Assumptions probe_exact.
Print Assumptions minor_exact.

(** This works even when the application to a fresh B is blocked.
    Weak head reduction of each whole function to a waiting recursor
    suffices. No visibility is needed on the right. *)
Lemma probe_steps U G x y X Y D :
  VCtxWF model U G ->
  VHasType model U G x (VForallE B D) -> VHasType model U G y (VForallE B D) ->
  VIsDefEqU model U G x X -> VIsDefEqU model U G y Y ->
  VIsDefEqU model U (prop::G) (probe x) (probe y) ->
  VIsDefEqU model U (prop::G) (probe X) (probe Y).
Proof.
  intros wg tx ty ex ey [R test]. pose proof (prop_wf wg) as w.
  pose proof (probe_eq (align_eq wg tx ex)) as l.
  pose proof (probe_eq (align_eq wg ty ey)) as h.
  exists R. exact (VDF_trans (VDF_symm (align_eq w (VIsDefEq_refl_l test) l))
    (VDF_trans test (align_eq w (VIsDefEq_refl_r test) h))).
Qed.

Definition waiting U G x := exists u m f, VIsDefEqU model U G x (r u m f).

Theorem waiting_exact U G x y D :
  VCtxWF model U G ->
  VHasType model U G x (VForallE B D) -> VHasType model U G y (VForallE B D) ->
  waiting U G x -> waiting U G y ->
  (VIsDefEq model U G x y (VForallE B D) <->
   VIsDefEqU model U (prop::G) (probe x) (probe y)).
Proof.
  intros wg tx ty (u&m&f&ex) (v&n&g&ey). split; [apply probe_eq|].
  intro h. pose proof (align_eq wg tx ex) as a. pose proof (align_eq wg ty ey) as b.
  pose proof (proj2 (probe_exact wg (VIsDefEq_refl_r a) (VIsDefEq_refl_r b))
    (probe_steps wg tx ty ex ey h)) as eq.
  exact (VDF_trans a (VDF_trans eq (VDF_symm b))).
Qed.

Theorem waiting_cut U u D x y :
  vlevel_wf U u ->
  VHasType model U [] x (VForallE B D) -> VHasType model U [] y (VForallE B D) ->
  waiting U [] x -> waiting U [] y ->
  (Visible U [prop;bottom_at u] (VApp x (VApp C (VBVar 0))) \/
   VHasType model U [prop] (vinst0 D (VApp C (VBVar 0))) prop) ->
  VIsDefEqU model U [bottom_at u] x y ->
  VIsDefEq model U [] x y (VForallE B D).
Proof.
  intros w tx ty a b test eq. apply (proj2 (@waiting_exact U [] x y D I tx ty a b)).
  unfold probe, vlift.
  rewrite (@vclosedN_vliftN_eq x _ 0 (proj1 (closed_typed tx))),
    (@vclosedN_vliftN_eq y _ 0 (proj1 (closed_typed ty))).
  exact (ex_intro _ _ (field_cut w tx ty eq test)).
Qed.

Theorem waiting_lambda U u D x y :
  vlevel_wf U u ->
  VHasType model U [] x (VForallE B D) -> VHasType model U [] y (VForallE B D) ->
  waiting U [] x -> waiting U [] y ->
  (Visible U [prop;bottom_at u] (VApp x (VApp C (VBVar 0))) \/
   VHasType model U [prop] (vinst0 D (VApp C (VBVar 0))) prop) ->
  VIsDefEqU model U [] (VLam (bottom_at u) x) (VLam (bottom_at u) y) ->
  VIsDefEq model U [] x y (VForallE B D).
Proof.
  intros w tx ty a b test h.
  exact (waiting_cut w tx ty a b test (proj2 (@lambda_reflect model U [] _ _ _
    Retract.wf (pi_implies_cast_fibers Retract.wf sorted_pi) I h))).
Qed.

Print Assumptions probe_steps.
Print Assumptions waiting_exact.
Print Assumptions waiting_cut.
Print Assumptions waiting_lambda.
