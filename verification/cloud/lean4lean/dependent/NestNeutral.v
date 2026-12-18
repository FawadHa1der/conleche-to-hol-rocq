(** Weak-head evaluation commutes with arbitrary substitutions. In
    the converse direction, no substitution image may already have
    a head. This includes every substitution of neutral spines. *)
From Joint Require Import SepMachine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive Neutral : VExpr -> Prop :=
| neu_var i : Neutral (VBVar i)
| neu_app f x : Neutral f -> Neutral (VApp f x).

Definition Headless t := forall h, ~ Wh t h.

Lemma neutral_no_wh t : Neutral t -> Headless t.
Proof.
  intro e. induction e; intros h w; inversion w; subst; eapply IHe; eassumption.
Qed.

Lemma neutral_subst t s :
  Neutral t -> (forall i, Neutral (s i)) -> Neutral (vsubst s t).
Proof. induction 1; intros h; [apply h|constructor; auto]. Qed.

Definition headSubst s h :=
  match h with
  | HSort u => HSort u
  | HPi A B => HPi (vsubst s A) (vsubst (vsubst_lift s) B)
  | HLam b => HLam (vsubst (vsubst_lift s) b)
  | HFill => HFill
  | HAtom u => HAtom u
  | HSection B => HSection (vsubst (vsubst_lift s) B)
  end.

Lemma wh_subst t h s : Wh t h -> Wh (vsubst s t) (headSubst s h).
Proof.
  intro w. induction w; cbn [headSubst vsubst] in *; try solve [constructor].
  - rewrite vsubst_vinst in IHw2. now eapply wh_beta; eassumption.
  - eapply wh_lookup; eassumption.
  - eapply wh_intro; eassumption.
  - unfold point in IHw2. cbn [vsubst] in IHw2. rewrite vsubst_vinst in IHw2.
    eapply wh_elim; eassumption.
Qed.

Lemma wh_reflect_aux s :
  (forall i, Headless (s i)) ->
  forall t h, Wh t h -> forall e, t = vsubst s e ->
    exists k, Wh e k /\ h = headSubst s k.
Proof.
  intros hs t h w.
  induction w as
    [u|a b|a b| |u|f x b h wf ifn wb ib|f x u wf ifn wx ix
    |f x a b wf ifn wx ix|f x b h wf ifn wb ib];
    intros e he; destruct e as [i|l|c us|p q|d t|d t]; cbn [vsubst] in he;
    try discriminate;
    try (exfalso; eapply hs; rewrite <- he; eauto using Wh);
    injection he as he; subst;
    try solve [eexists; split; [constructor|reflexivity]].
  - destruct (ifn p eq_refl) as [k [wk ek]]. destruct k; try discriminate.
    injection ek as ek. subst.
    destruct (ib (vinst0 b0 q) (eq_sym (vsubst_vinst _ _ _))) as [k [w e]].
    exists k. split; [eapply wh_beta; eassumption|exact e].
  - destruct (ifn p eq_refl) as [k [wk ek]]. destruct k; try discriminate.
    destruct (ix q eq_refl) as [l [wl el]]. destruct l; try discriminate.
    injection el as el. subst. eexists. split; [eapply wh_lookup; eassumption|reflexivity].
  - destruct (ifn p eq_refl) as [k [wk ek]]. destruct k; try discriminate.
    destruct (ix q eq_refl) as [l [wl el]]. destruct l; try discriminate.
    injection el as ea eb. subst.
    eexists. split; [eapply wh_intro; eassumption|reflexivity].
  - destruct (ifn p eq_refl) as [k [wk ek]]. destruct k; try discriminate.
    injection ek as ek. subst.
    destruct (ib (point (vinst0 B q))
      ltac:(unfold point; cbn [vsubst]; now rewrite vsubst_vinst)) as [k [w e]].
    exists k. split; [eapply wh_elim; eassumption|exact e].
Qed.

Theorem wh_reflect s t h :
  (forall i, Headless (s i)) ->
  (Wh (vsubst s t) h <-> exists k, Wh t k /\ h = headSubst s k).
Proof.
  intro hs. split.
  - intro w. exact (wh_reflect_aux hs w eq_refl).
  - intros [k [w ->]]. exact (wh_subst s w).
Qed.

Theorem headless_subst s t :
  (forall i, Headless (s i)) -> (Headless (vsubst s t) <-> Headless t).
Proof.
  intro hs. split.
  - intros h k w. exact (h _ (wh_subst s w)).
  - intros h k w. destruct (wh_reflect_aux hs w eq_refl) as [l [wl _]].
    exact (h _ wl).
Qed.

Print Assumptions wh_subst.
Print Assumptions wh_reflect.
Print Assumptions headless_subst.
