(** Recover a source weak head from a run of the pointed PER machine.
    A point applied to any spine can only produce an atom, atom point, or a section.
    It cannot be mistaken for a source lambda, sort or product. Conversely
    a target atom, atom point or section in the image must have come from a variable spine.
    No subject reduction or well-typedness is needed for this simulation. *)
From LeanPort Require Import PatternConfluence InjectivityPreservation.
From Joint Require Import NestNeutral NestPoint.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition IsPoint x := exists A, x = point A.
Definition PointSub (s : VSubst) := forall i, IsPoint (s i).

Definition Origin (s : VSubst) (e : VExpr) (h : Head) : Prop :=
  match h with
  | HSort u => e = VSort u
  | HPi A B => exists X Y, e = VForallE X Y /\
                        A = vsubst s X /\ B = vsubst (vsubst_lift s) Y
  | HLam b => exists X Y, e = VLam X Y /\ b = vsubst (vsubst_lift s) Y
  | HAtom _ | HAtomPoint | HSection _ => Neutral e
  | HFill => False
  end.

Lemma point_origin s e A h : Neutral e -> Wh (point A) h -> Origin s e h.
Proof.
  intros ne w. inversion w; subst; try exact ne;
    match goal with hw : Wh (VConst NameAnon []) _ |- _ => inversion hw end.
Qed.

Lemma neutral_normal U G e : Neutral e -> VWHNF venv_empty U vpat_empty G e.
Proof.
  intro ne. induction ne.
  - apply VWHNF_bvar.
  - intros e step. inversion step; subst.
    + eapply IHne; eassumption.
    + eapply VIsMajorPremise_vpat_empty; eassumption.
    + inversion ne.
    + contradiction.
Qed.

Lemma no_marker_step U G x y :
  VWHRed venv_empty U vpat_empty G x y ->
  vexpr_no_const NameAnon x -> vexpr_no_const NameAnon y.
Proof.
  induction 1; cbn; intro h.
  - split; [apply IHVWHRed|]; tauto.
  - exfalso. eapply VIsMajorPremise_vpat_empty; eassumption.
  - destruct h as [[_ hb] ha]. now apply vexpr_no_const_vinst.
  - contradiction.
Qed.

Lemma no_marker_steps U G x y :
  VWHRedS venv_empty U vpat_empty G x y ->
  vexpr_no_const NameAnon x -> vexpr_no_const NameAnon y.
Proof.
  intros r ok. induction r; [exact ok|]. eapply no_marker_step; eassumption.
Qed.

Section Recover.
Context {s : VSubst} (points : PointSub s) (U : nat) (G : list VExpr).

Lemma recover_raw x h :
  Wh x h -> forall t, x = vsubst s t -> vexpr_no_const NameAnon t ->
  exists e, VWHRedS venv_empty U vpat_empty G t e /\
            VWHNF venv_empty U vpat_empty G e /\ Origin s e h.
Proof.
  intro w.
  induction w as
    [u|a b|a b| |u|f x b h wf ifn wb ib|f x u wf ifn wx ix
    |f x u wf ifn wx ix|f x a b wf ifn wx ix|f x b h wf ifn wb ib];
    intros t he ok;
    destruct t as [i|l|c us|p q|d t|d t]; cbn [vsubst] in he;
    try discriminate.
  all: try solve [
    exists (VBVar i); split; [exact VRTC_rfl|]; split; [apply VWHNF_bvar|];
    destruct (points i) as [A ea]; eapply (@point_origin s (VBVar i) A _); [constructor|];
    rewrite <- ea, <- he; eauto using Wh].
  all: injection he as he; subst; cbn [vexpr_no_const] in ok.
  - eexists. split; [exact VRTC_rfl|]. split; [apply VWHNF_sort|reflexivity].
  - eexists. split; [exact VRTC_rfl|]. split; [apply VWHNF_forallE|].
    cbn [Origin]. eexists; eexists; repeat split; reflexivity.
  - eexists. split; [exact VRTC_rfl|]. split; [apply VWHNF_lam|].
    cbn [Origin]. eexists; eexists; repeat split; reflexivity.
  - contradiction.
  - contradiction.
  - destruct (ifn p eq_refl (proj1 ok)) as [e [r [_ [X [Y [-> ->]]]]]].
    pose proof (proj2 (no_marker_steps r (proj1 ok))) as safe.
    destruct (ib (vinst0 Y q) (eq_sym (vsubst_vinst _ _ _))
      (vexpr_no_const_vinst safe (proj2 ok) 0)) as [z [rz good]].
    exists z. split; [|exact good].
    exact (VRTC_trans (VRTC_tail (VWHRedS_app q r) (VWHR_beta G X Y q)) rz).
  - destruct (ifn p eq_refl (proj1 ok)) as [e [_ [_ []]]].
  - destruct (ifn p eq_refl (proj1 ok)) as [e [_ [_ []]]].
  - destruct (ifn p eq_refl (proj1 ok)) as [e [_ [_ []]]].
  - destruct (ifn p eq_refl (proj1 ok)) as [e [r [_ ne]]].
    pose proof (neu_app q ne) as sp.
    exists (VApp e q). split; [exact (VWHRedS_app q r)|].
    split; [exact (@neutral_normal U G _ sp)|exact (@point_origin s _ _ _ sp wb)].
Qed.
End Recover.

Theorem recover_head {U G s t T h} :
  PointSub s -> VHasType venv_empty U G t T -> VCtxWF venv_empty U G ->
  Wh (vsubst s t) h ->
  exists e, VWHRedS venv_empty U vpat_empty G t e /\
            VWHNF venv_empty U vpat_empty G e /\ Origin s e h.
Proof.
  intros ps wt wg wh.
  assert (absent : venv_constants venv_empty NameAnon = None) by reflexivity.
  destruct (VEnvWF_no_const VEnvWF_empty absent) as [cs ds].
  pose proof (VCtxWF_no_const VEnvWF_empty absent wg) as safe.
  pose proof (proj1 (VIsDefEq_no_const absent cs ds safe wt)) as tm.
  exact (recover_raw ps U G wh eq_refl tm).
Qed.

Print Assumptions point_origin.
Print Assumptions neutral_normal.
Print Assumptions recover_raw.
Print Assumptions recover_head.
