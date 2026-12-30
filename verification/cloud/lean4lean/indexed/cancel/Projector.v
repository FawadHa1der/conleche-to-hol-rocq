(** Restrict a dependent function to constructors and extend it back
    by dependent elimination. This defines an idempotent operation on
    typed terms modulo definitional equality, with an exact image. *)
From Cancel Require Export Field.
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition sections m := VForallE B (eta_tail m).
Definition restrict x := VLam prop (probe x).
Definition extend u m x := r u m (restrict x).

Section Projector.
Context {U : nat} {G : list VExpr} {u : VLevel} {m : VExpr}.
Context (wg : VCtxWF model U G) (w : vlevel_wf U u) (tm : VHasType model U G m (motive u)).

Lemma restrict_type x : VHasType model U G x (sections m) ->
  VHasType model U G (restrict x) (vinst0 minor m).
Proof.
  intro tx.
  pose proof (VHasType_app (tc Focus.known _) (@VDF_bvar model U _ _ _
    (VLookupZero prop G))) as arg.
  pose proof (VIsDefEq_weak prop (VEnvWF_closed Retract.wf) tx) as h.
  unfold sections, eta_tail, vlift in h. cbn [vliftN] in h.
  rewrite (@vliftN_vliftN m 1 1 0 1) in h by lia.
  pose proof (VHasType_app h arg) as p.
  change (VHasType model U (prop::G) (probe x)
    (VApp (vinst (vliftN 2 0 m) (VApp C (VBVar 0)) 0) (VApp C (VBVar 0)))) in p.
  rewrite (@vinst_vliftN_gen m (VApp C (VBVar 0)) 1 0 0) in p by lia.
  exact (VHasType_lam (VHasType_sort model U G VLZero I) p).
Qed.

Lemma extend_type x : VHasType model U G x (sections m) ->
  VHasType model U G (extend u m x) (sections m).
Proof. intro tx. exact (canonical w tm (restrict_type tx)). Qed.

Lemma extend_waits x : VHasType model U G x (sections m) -> waiting U G (extend u m x).
Proof. intro tx. exists u,m,(restrict x),(sections m). exact (extend_type tx). Qed.

Lemma extend_steps x : Steps (probe (extend u m x)) (probe x).
Proof.
  pose proof (VRTC_tail (probe_iota u m (restrict x))
    (step_beta prop (vliftN 1 1 (probe x)) (VBVar 0))) as p.
  unfold vinst0 in p. now rewrite vinst_vliftN_bvar0 in p.
Qed.

Lemma extend_probe x : VHasType model U G x (sections m) ->
  VIsDefEqU model U (prop::G) (probe (extend u m x)) (probe x).
Proof.
  intro tx. destruct (probe_eq (extend_type tx)) as [R t].
  exact (ex_intro _ _ (steps_subject (prop_wf wg) (extend_steps x) t)).
Qed.

(** The image consists exactly of sections equal to an eliminator.
    Each equivalence class of tests has exactly one such representative
    modulo definitional equality. *)
Theorem representative x y :
  VHasType model U G x (sections m) -> VHasType model U G y (sections m) ->
  waiting U G y ->
  (VIsDefEq model U G (extend u m x) y (sections m) <->
   VIsDefEqU model U (prop::G) (probe x) (probe y)).
Proof.
  intros tx ty wait.
  rewrite (waiting_exact wg (extend_type tx) ty (extend_waits tx) wait).
  destruct (extend_probe tx) as [R e]. pose proof (prop_wf wg) as wf.
  split; intro h; exists R.
  - exact (VDF_trans (VDF_symm e) (align_eq wf (VIsDefEq_refl_l e) h)).
  - exact (VDF_trans e (align_eq wf (VIsDefEq_refl_r e) h)).
Qed.

Theorem fixed_iff x : VHasType model U G x (sections m) ->
  (VIsDefEq model U G (extend u m x) x (sections m) <-> waiting U G x).
Proof.
  intro tx. split.
  - intro h. exists u,m,(restrict x),(sections m). exact (VDF_symm h).
  - intro wait. exact (proj2 (representative tx tx wait) (probe_eq tx)).
Qed.

Theorem idempotent x : VHasType model U G x (sections m) ->
  VIsDefEq model U G (extend u m (extend u m x)) (extend u m x) (sections m).
Proof.
  intro tx. exact (proj2 (fixed_iff (extend_type tx)) (extend_waits tx)).
Qed.

Theorem same_extension x y :
  VHasType model U G x (sections m) -> VHasType model U G y (sections m) ->
  (VIsDefEq model U G (extend u m x) (extend u m y) (sections m) <->
   VIsDefEqU model U (prop::G) (probe x) (probe y)).
Proof.
  intros tx ty. rewrite (representative tx (extend_type ty) (extend_waits ty)).
  destruct (extend_probe ty) as [R e]. pose proof (prop_wf wg) as wf.
  split; intro h; exists R.
  - exact (VDF_trans (VDF_symm (align_eq wf (VIsDefEq_refl_l e) (VIsDefEqU_symm h))) e).
  - exact (VDF_trans (VDF_symm (align_eq wf (VIsDefEq_refl_r e) (VIsDefEqU_symm h)))
      (VDF_symm e)).
Qed.
End Projector.

Print Assumptions restrict_type.
Print Assumptions extend_type.
Print Assumptions extend_waits.
Print Assumptions extend_steps.
Print Assumptions extend_probe.
Print Assumptions representative.
Print Assumptions fixed_iff.
Print Assumptions idempotent.
Print Assumptions same_extension.
