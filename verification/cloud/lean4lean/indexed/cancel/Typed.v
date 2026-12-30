(** The lambda test can be restricted to *closed, independently typed*
    endpoints at one closed common type. The upper equality can even be
    required at its canonical constant product. No recovery of typings is
    part of the restricted test. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction StrengthClosed WeakHead.
From Reach Require Retract Gap.
From Cancel Require Export Recover.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := model.
Local Abbreviation cl := (VEnvWF_closed Retract.wf).

Definition typed_test := forall U u T x y, vlevel_wf U u ->
  VHasType E U [] x T -> VHasType E U [] y T ->
  VIsDefEq E U [] (VLam (bottom_at u) x) (VLam (bottom_at u) y)
    (VForallE (bottom_at u) T) ->
  VIsDefEq E U [] x y T.

Definition typed_bottom := forall U u T x y, vlevel_wf U u ->
  VHasType E U [] x T -> VHasType E U [] y T ->
  VIsDefEqU E U [bottom_at u] x y -> VIsDefEq E U [] x y T.

Lemma closed_typed U x T : VHasType E U [] x T -> vclosed x /\ vclosed T.
Proof.
  intro h. destruct (VIsDefEq_closedN cl h I) as [cx [_ ct]]. auto.
Qed.

Lemma typed_under U u x T : VHasType E U [] x T -> VHasType E U [bottom_at u] x T.
Proof. exact (VIsDefEq_weak0 [bottom_at u] cl). Qed.

Lemma test_to_bottom : typed_test -> typed_bottom.
Proof.
  intros test U u T x y w a b h. apply (test U u T x y w a b).
  destruct (bottom_type E U u [] w) as [v d].
  exact (VDF_lamDF d (@align_eq U [bottom_at u] x y T (conj I (ex_intro _ v d)) (typed_under u a) h)).
Qed.

(** The type of both enclosed terms is built once, from their common
    result type and the domains of the local telescope. *)
Lemma typed_enclose U G x y T :
  VCtxWF E U G -> VHasType E U G x T -> VHasType E U G y T ->
  exists R, VHasType E U [] (enclose G x) R /\ VHasType E U [] (enclose G y) R.
Proof.
  revert x y T. induction G as [|A G ih]; intros x y T wg hx hy.
  - exists T. auto.
  - destruct wg as [tail [u h]].
    exact (ih _ _ _ tail (VHasType_lam h hx) (VHasType_lam h hy)).
Qed.

Lemma one_down : typed_bottom -> forall U k G H x y T,
  VCtxWF E U G -> VCtxWF E U H -> VCtxLiftN 1 k G H ->
  VHasType E U G x T -> VHasType E U G y T ->
  VIsDefEqU E U H (vliftN 1 k x) (vliftN 1 k y) -> VIsDefEqU E U G x y.
Proof.
  intros test U k G H x y T wg wh w tx ty h.
  destruct (single_to_bottom E U k G H x y Retract.wf w wh h) as
    (u&wu&cg&wb&cx&cy&eq).
  destruct (typed_enclose wg tx ty) as (R&a&b).
  pose proof (test U u R _ _ wu a b (@enclose_preserve E U [bottom_at u] G x y wb eq)) as e.
  destruct (@enclose_reflect E U [] G x y Retract.wf (pi_implies_cast_fibers Retract.wf sorted_pi)
    I (ex_intro _ R e)) as [_ result]. now rewrite app_nil_r in result.
Qed.

(** Peel a cut without assuming inverse weakening. Bindings above the
    cut can be retyped directly from the smaller well-formed context. *)
Lemma peel U n k G H : VCtxLiftN (S n) k G H ->
  VCtxWF E U G -> VCtxWF E U H ->
  exists M, VCtxWF E U M /\ VCtxLiftN n k G M /\ VCtxLiftN 1 k M H.
Proof.
  intro step. remember (S n) as width eqn:hw in step.
  induction step as [As G len|k G H A step ih]; intros wg wh.
  - destruct As as [|T As]; cbn in len; [lia|].
    exists (As ++ G). split; [exact (proj1 wh)|].
    split; [apply VCtxLiftN_zero; lia|apply VCtxLiftN_one].
  - destruct wg as [wg [u ty]].
    destruct (ih wg (proj1 wh)) as (M&wm&first&last). subst width.
    exists (vliftN n k A :: M). split.
    + exact (strat_cons wm (VIsDefEq_weakN cl ty first)).
    + split; [now apply VCtxLiftN_succ|].
      pose proof (@VCtxLiftN_succ 1 k M H (vliftN n k A) last) as lifted.
      now rewrite vliftN_comp in lifted.
Qed.

Theorem typed_suffices : typed_bottom -> DownAt.
Proof.
  intros test U n k G H x y T wg wh w tx ty. revert H wh w.
  induction n as [|n ih]; intros H wh w h.
  - rewrite (StrengthReduction.lift_zero k G H w). now rewrite !vliftN_zero in h.
  - destruct (peel w wg wh) as (M&wm&first&last).
    apply (ih M wm first).
    apply (@one_down test U k M H _ _ _ wm wh last (VIsDefEq_weakN cl tx first) (VIsDefEq_weakN cl ty first)).
    now rewrite !vliftN_comp.
Qed.

Theorem typed_exact : DefEqInjectivity E <-> typed_test.
Proof.
  split.
  - intros inj U u T x y wu a b eq.
    exact (@align_eq U [] x y T I a (proj1 last_field inj U u x y wu
      (proj1 (closed_typed a)) (proj1 (closed_typed b)) (ex_intro _ _ eq))).
  - intro h. exact (down_at_suffices (typed_suffices (test_to_bottom h))).
Qed.

Theorem typed_admission : typed_test -> ~ Gap.preserves.
Proof. intro h. exact (Gap.conditional (proj2 typed_exact h)). Qed.

Print Assumptions closed_typed.
Print Assumptions typed_under.
Print Assumptions test_to_bottom.
Print Assumptions typed_enclose.
Print Assumptions one_down.
Print Assumptions peel.
Print Assumptions typed_suffices.
Print Assumptions typed_exact.
Print Assumptions typed_admission.
