(** Constant motives and constant methods already carry the entire
    typed inverse-weakening problem. At a single fixed closed constructor
    the waiting recursor computes back to its payload. The field is a
    proposition, and no proof of that proposition is required. *)
From Cancel Require Export Field.
From Joint Require Import StrengthReduction.
From LeanPort Require Import PatternConfluence.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition carry v T x := r v (VLam B T) (VLam prop x).
Definition point := VApp C strat_bottom.

Lemma point_type U G : VHasType model U G point B.
Proof. exact (VHasType_app (tc Focus.known _) (strat_bottom_typed model U G)). Qed.

Lemma family_at U G v T a : VHasType model U [] T (VSort v) ->
  VHasType model U G a B ->
  VIsDefEq model U G (VApp (vlift (VLam B T)) a) T (VSort v).
Proof.
  intros tt ta. pose proof (proj1 (closed_typed tt)) as ct.
  pose proof (VDF_beta (VIsDefEq_weak0 (B::G) (VEnvWF_closed Retract.wf) tt) ta) as beta.
  assert (c : vclosed (VLam B T)).
  { split; [exact I|exact (vclosedN_mono T (Nat.le_0_l 1) ct)]. }
  unfold vlift. rewrite (@vclosedN_vliftN_eq _ _ 0 c).
  unfold vinst0 in beta. rewrite (@vclosedN_vinst_eq _ _ 0 ct) in beta. exact beta.
Qed.

Lemma carry_type U v T x : VHasType model U [] T (VSort v) ->
  VHasType model U [] x T -> VHasType model U [] (carry v T x) (VForallE B T).
Proof.
  intros tt tx. pose proof (VEnvWF_closed Retract.wf) as cl.
  pose proof (@tb model U Focus.known []) as b.
  pose proof (VHasType_lam b (VIsDefEq_weak0 [B] cl tt)) as tm.
  pose proof (VHasType_app (tc Focus.known _) (@VDF_bvar model U _ _ _
    (VLookupZero prop []))) as tag.
  pose proof (VHasType_lam (VHasType_sort model U [] VLZero I)
    (VDF_defeqDF (VDF_symm (family_at tt tag)) (VIsDefEq_weak0 [prop] cl tx))) as tf.
  pose proof (@VIsDefEq_sort_r model U [] _ _ _ Retract.wf I tt) as wv.
  exact (VDF_defeqDF (VDF_forallEDF b (family_at tt
    (@VDF_bvar model U _ _ _ (VLookupZero B []))))
    (canonical wv tm tf)).
Qed.

Lemma carry_steps v T x : vclosed x -> Steps (VApp (carry v T x) point) x.
Proof.
  intro cx.
  pose proof (VRTC_tail (VRTC_tail VRTC_rfl
    (step_iota v (VLam B T) (VLam prop x) strat_bottom))
    (step_beta prop x strat_bottom)) as path.
  unfold vinst0 in path. now rewrite (@vclosedN_vinst_eq x _ 0 cx) in path.
Qed.

Lemma carry_reflect U G v T x y : VCtxWF model U G ->
  vclosed T -> vclosed x -> vclosed y ->
  VIsDefEq model U G (carry v T x) (carry v T y) (VForallE B T) ->
  VIsDefEq model U G x y T.
Proof.
  intros wg ct cx cy h. pose proof (VDF_appDF h (point_type U G)) as eq.
  unfold vinst0 in eq. rewrite (@vclosedN_vinst_eq T _ 0 ct) in eq.
  pose proof (steps_subject wg (carry_steps v T cx) (VIsDefEq_refl_l eq)) as l.
  pose proof (steps_subject wg (carry_steps v T cy) (VIsDefEq_refl_r eq)) as r.
  exact (VDF_trans (VDF_symm l) (VDF_trans eq r)).
Qed.

Lemma carry_preserve U G v T x y : VCtxWF model U G ->
  VHasType model U [] T (VSort v) ->
  VHasType model U [] x T -> VHasType model U [] y T ->
  VIsDefEqU model U G x y ->
  VIsDefEq model U G (carry v T x) (carry v T y) (VForallE B T).
Proof.
  intros wg tt tx ty h. pose proof (VEnvWF_closed Retract.wf) as cl.
  apply (proj2 (minor_exact wg (VIsDefEq_weak0 G cl (carry_type tt tx))
    (VIsDefEq_weak0 G cl (carry_type tt ty)))).
  pose proof (VIsDefEq_weak prop cl (align_eq wg (VIsDefEq_weak0 G cl tx) h)) as eq.
  unfold vlift in eq. rewrite (@vclosedN_vliftN_eq x _ 0 (proj1 (closed_typed tx))),
    (@vclosedN_vliftN_eq y _ 0 (proj1 (closed_typed ty))),
    (@vclosedN_vliftN_eq T _ 0 (proj2 (closed_typed tx))) in eq.
  pose proof (VHasType_app (tc Focus.known _) (@VDF_bvar model U _ _ _
    (VLookupZero prop G))) as tag.
  exact (VDF_lamDF (VHasType_sort model U G VLZero I)
    (VDF_defeqDF (VDF_symm (family_at tt tag)) eq)).
Qed.

Theorem carry_exact U G v T x y : VCtxWF model U G ->
  VHasType model U [] T (VSort v) ->
  VHasType model U [] x T -> VHasType model U [] y T ->
  (VIsDefEq model U G (carry v T x) (carry v T y) (VForallE B T) <->
   VIsDefEq model U G x y T).
Proof.
  intros wg tt tx ty. split.
  - exact (carry_reflect wg (proj2 (closed_typed tx)) (proj1 (closed_typed tx))
      (proj1 (closed_typed ty))).
  - intro h. exact (carry_preserve wg tt tx ty (ex_intro _ _ h)).
Qed.

(** Both tests use the same level, the very same constant motive, and
    the same literal nondependent product type. The variables bound by
    the motive and by both methods are absent from their bodies. *)
Definition carrier_test := forall U u v T x y,
  vlevel_wf U u -> vlevel_wf U v -> vclosed T -> vclosed x -> vclosed y ->
  VHasType model U [] (carry v T x) (VForallE B T) ->
  VHasType model U [] (carry v T y) (VForallE B T) ->
  VIsDefEqU model U [bottom_at u] (carry v T x) (carry v T y) ->
  VIsDefEq model U [] (carry v T x) (carry v T y) (VForallE B T).

Theorem carrier_iff : DefEqInjectivity model <-> carrier_test.
Proof.
  split.
  - intros inj U u v T x y wu _ _ _ _.
    exact (@test_to_bottom (proj1 typed_exact inj) U u (VForallE B T)
      (carry v T x) (carry v T y) wu).
  - intro test. apply down_at_suffices, typed_suffices.
    intros U u T x y wu tx ty h.
    destruct (@VIsDefEq_isType model U [] _ _ _ Retract.wf I tx) as [v tt].
    pose proof (@VIsDefEq_sort_r model U [] _ _ _ Retract.wf I tt) as wv.
    apply (proj1 (@carry_exact U [] v T x y I tt tx ty)).
    exact (test U u v T x y wu wv (proj2 (closed_typed tx))
      (proj1 (closed_typed tx)) (proj1 (closed_typed ty)) (carry_type tt tx)
      (carry_type tt ty) (ex_intro _ _ (carry_preserve (bottom_wf wu) tt tx ty h))).
Qed.

Print Assumptions point_type.
Print Assumptions family_at.
Print Assumptions carry_type.
Print Assumptions carry_steps.
Print Assumptions carry_reflect.
Print Assumptions carry_preserve.
Print Assumptions carry_exact.
Print Assumptions carrier_iff.
