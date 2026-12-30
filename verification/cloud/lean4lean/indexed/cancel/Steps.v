(** Weak-head reduction including the singleton's computation rule.
    Renaming reflection concerns raw syntax alone. Subject reduction
    then runs in the smaller context with its original typing proof. *)
From LeanPort Require Import PatternConfluence.
From Cancel Require Export Recover.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive Step : VExpr -> VExpr -> Prop :=
| step_beta A b a : Step (VApp (VLam A b) a) (vinst0 b a)
| step_iota u m f p : Step (Retract.eliminate u m f (VApp C p)) (VApp f p)
| step_left f g a : Step f g -> Step (VApp f a) (VApp g a)
| step_major u m f x y : Step x y ->
    Step (Retract.eliminate u m f x) (Retract.eliminate u m f y).

Definition Steps := VRTClosure Step.

Lemma step_subject U G a b T :
  VCtxWF model U G -> Step a b -> VHasType model U G a T ->
  VIsDefEq model U G a b T.
Proof.
  intros wg r. revert T. induction r as
    [A b a|u m f p|f g a _ ih|u m f x y _ ih]; intros T h.
  - destruct (VHasType_app_inv Retract.wf wg h) as [X [Y [lam ta]]].
    destruct (VHasType_lam_inv Retract.wf wg lam) as [[s tA] [Z tb]].
    pose proof (argument wg lam ta (VHasType_lam tA tb)) as arg.
    exact (align_eq wg h (ex_intro _ _ (VDF_beta tb arg))).
  - destruct (VHasType_app_inv Retract.wf wg h) as [A [D [tfun tcx]]].
    destruct (VHasType_app_inv Retract.wf wg tcx) as [P [Q [tC tp]]].
    destruct (VHasType_app_inv Retract.wf wg tfun) as [X [Y [tpre tf]]].
    destruct (VHasType_app_inv Retract.wf wg tpre) as [L [R [tF tm]]].
    destruct (VHasType_const_inv Retract.wf wg tF) as [ci [_ [wf _]]].
    inversion wf as [|? ? wu _]; subst.
    pose proof (recursor_type G wu) as tR.
    pose proof (argument wg tF tm tR) as hm.
    pose proof (argument wg tpre tf (VHasType_app tR hm)) as hf.
    pose proof (argument wg tC tp (tc Focus.known _)) as hp.
    pose (W := {| arity := U; target := G; values := []; site_wf := wg |}).
    exact (align_eq wg h (ex_intro _ _ (@iota_at W u m f p wu hm hf hp))).
  - destruct (VHasType_app_inv Retract.wf wg h) as [A [D [hf ha]]].
    exact (align_eq wg h (ex_intro _ _ (VDF_appDF (ih _ hf) ha))).
  - destruct (VHasType_app_inv Retract.wf wg h) as [A [D [hf hx]]].
    exact (align_eq wg h (ex_intro _ _ (VDF_appDF hf (ih _ hx)))).
Qed.

Theorem steps_subject U G a b T :
  VCtxWF model U G -> Steps a b -> VHasType model U G a T ->
  VIsDefEq model U G a b T.
Proof.
  intros wg r h. induction r as [|x y _ ih one].
  - exact h.
  - exact (VDF_trans ih (step_subject wg one (VIsDefEq_refl_r ih))).
Qed.

Lemma unlift_rec r x u m f a : Retract.eliminate u m f a = vlift' r x ->
  exists M F' A, x = Retract.eliminate u M F' A /\
    m = vlift' r M /\ f = vlift' r F' /\ a = vlift' r A.
Proof.
  unfold Retract.eliminate.
  destruct x as [| | |g x| |]; cbn [vlift']; try discriminate.
  destruct g as [| | |k h| |]; cbn [vlift']; try discriminate.
  destruct k as [| | |c l| |]; cbn [vlift']; try discriminate.
  intro E. injection E as Ec El Eh Ex.
  assert (Eq : VConst F [u] = c) by exact (proj1 (vlift'_inj r (VConst F [u]) c) Ec).
  subst c. exists l,h,x. auto.
Qed.

Lemma step_unlift r a b : Step a b -> forall x, a = vlift' r x ->
  exists y, b = vlift' r y /\ Step x y.
Proof.
  induction 1 as [A b a|u m f p|f g a _ ih|u m f a b _ ih]; intros x E.
  - destruct x as [| | |f t| |]; cbn [vlift'] in E; try discriminate.
    destruct f as [| | | |X Y|]; cbn [vlift'] in E; try discriminate.
    injection E as -> -> ->. exists (vinst0 Y t).
    split; [symmetry; apply vlift'_vinst_hi|constructor].
  - destruct (unlift_rec E) as [M [g [y [-> [-> [-> Ey]]]]]].
    destruct y as [| | |c q| |]; cbn [vlift'] in Ey; try discriminate.
    injection Ey as Ec Ep.
    assert (Eq : C = c) by exact (proj1 (vlift'_inj r C c) Ec).
    subst c. exists (VApp g q). split; [now rewrite Ep|constructor].
  - destruct x as [| | |p q| |]; cbn [vlift'] in E; try discriminate.
    injection E as Ef ->. destruct (ih p Ef) as [y [-> step]].
    exists (VApp y q). split; [reflexivity|apply step_left; exact step].
  - destruct (unlift_rec E) as [M [g [y [-> [-> [-> Ey]]]]]].
    destruct (ih y Ey) as [z [-> step]].
    exists (Retract.eliminate u M g z).
    split; [reflexivity|apply step_major; exact step].
Qed.

Theorem steps_unlift r a b : Steps a b -> forall x, a = vlift' r x ->
  exists y, b = vlift' r y /\ Steps x y.
Proof.
  intros red x E. induction red as [|p q _ ih one].
  - exists x. exact (conj E VRTC_rfl).
  - destruct ih as [t [s h]]. destruct (step_unlift one s) as [y [e k]].
    exists y. exact (conj e (VRTC_tail h k)).
Qed.

Theorem steps_reduce U H a b : Steps a b ->
  forall r G x T, VCtxLift' r G H ->
    VCtxWF model U G -> VCtxWF model U H ->
    a = vlift' r x -> VHasType model U G x T ->
    exists y, b = vlift' r y /\ VIsDefEq model U G x y T.
Proof.
  intros red r G x T _ wg _ h ty.
  destruct (steps_unlift red h) as [y [e s]].
  exists y. exact (conj e (steps_subject wg s ty)).
Qed.

Print Assumptions step_subject.
Print Assumptions steps_subject.
Print Assumptions unlift_rec.
Print Assumptions step_unlift.
Print Assumptions steps_unlift.
Print Assumptions steps_reduce.
