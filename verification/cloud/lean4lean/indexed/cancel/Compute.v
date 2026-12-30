(** Equivalence between head observations and finite reduction paths.
    Reifying a head remembers all discarded annotations and arguments
    existentially. This also works for partially applied constants. *)
From LeanPort Require Import PatternConfluence.
From Cancel Require Export Steps.
From Reach Require Retract.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition Canonical e h : Prop :=
  match h with
  | HSort u => e = VSort u
  | HPi A D => e = VForallE A D
  | HLam b => exists A, e = VLam A b
  | HB => e = B
  | HC => e = C
  | HF => exists u, e = VConst F [u]
  | HM => exists u m, e = VApp (VConst F [u]) m
  | HReady f => exists u m, e = VApp (VApp (VConst F [u]) m) f
  | HTag p => e = VApp C p
  end.

Lemma canonical_wh e h : Canonical e h -> Wh e h.
Proof.
  destruct h; cbn [Canonical]; intros H;
    repeat match goal with
    | exH : exists _, _ |- _ => destruct exH as [? ?]
    end; subst; repeat constructor.
Qed.

Lemma steps_left f g a : Steps f g -> Steps (VApp f a) (VApp g a).
Proof.
  induction 1 as [|x y _ ih red].
  - exact VRTC_rfl.
  - exact (VRTC_tail ih (step_left a red)).
Qed.

Lemma steps_major u m f a b : Steps a b ->
  Steps (Retract.eliminate u m f a) (Retract.eliminate u m f b).
Proof.
  induction 1 as [|x y _ ih red].
  - exact VRTC_rfl.
  - exact (VRTC_tail ih (step_major u m f red)).
Qed.

Lemma wh_steps e h : Wh e h -> exists t, Steps e t /\ Canonical t h.
Proof.
  induction 1 as
    [u |A D|A b| | |u|f x _ ih|f x _ ih|f g _ ih|
     f g x p h _ ih _ ix _ ip|f x b h _ ih _ ib].
  - exists (VSort u). exact (conj VRTC_rfl eq_refl).
  - exists (VForallE A D). exact (conj VRTC_rfl eq_refl).
  - exists (VLam A b). split; [exact VRTC_rfl|exists A; reflexivity].
  - exists B. exact (conj VRTC_rfl eq_refl).
  - exists C. exact (conj VRTC_rfl eq_refl).
  - exists (VConst F [u]). split; [exact VRTC_rfl|exists u; reflexivity].
  - destruct ih as [c [r ->]]. exists (VApp C x). exact (conj (steps_left x r) eq_refl).
  - destruct ih as [c [r [u ->]]].
    exists (VApp (VConst F [u]) x). split; [exact (steps_left x r)|exists u,x; reflexivity].
  - destruct ih as [c [r [u [m ->]]]].
    exists (VApp (VApp (VConst F [u]) m) g).
    split; [exact (steps_left g r)|exists u,m; reflexivity].
  - destruct ih as [c [r [u [m ->]]]]. destruct ix as [a [s ->]].
    destruct ip as [t [k j]]. exists t. split; [|exact j].
    exact (VRTC_trans (steps_left x r)
      (VRTC_trans (steps_major u m g s) (VRTC_head (step_iota u m g p) k))).
  - destruct ih as [c [r [A ->]]]. destruct ib as [t [k j]].
    exists t. split; [|exact j].
    exact (VRTC_trans (steps_left x r) (VRTC_head (step_beta A b x) k)).
Qed.

Lemma eliminate_wh u m f x h :
  Wh (Retract.eliminate u m f x) h <-> exists p, Wh x (HTag p) /\ Wh (VApp f p) h.
Proof.
  assert (ready : Wh (VApp (VApp (VConst F [u]) m) f) (HReady f)) by repeat constructor.
  split.
  - intros H. inversion H; subst;
      match goal with
      | K : Wh (VApp (VApp (VConst F [u]) m) f) _ |- _ =>
          pose proof (wh_unique ready K) as Q; inversion Q; subst
      end. eauto.
  - intros [p [k l]]. exact (wh_iota ready k l).
Qed.

Lemma step_same e t : Step e t -> Same e t.
Proof.
  induction 1 as [A b a|u m f p|f g a _ ih|u m f x y _ ih].
  - apply same_beta.
  - apply same_iota.
  - apply same_app. exact ih.
  - intros h. rewrite !eliminate_wh. split; intros [p [k j]];
      exists p; split; [apply ih| |apply ih|]; assumption.
Qed.

Theorem steps_same e t : Steps e t -> Same e t.
Proof.
  induction 1 as [|x y _ ih r].
  - apply same_refl.
  - intros h. transitivity (Wh x h); [apply ih|apply (step_same r)].
Qed.

Theorem wh_iff_steps e h : Wh e h <-> exists t, Steps e t /\ Canonical t h.
Proof.
  split; [apply wh_steps|]. intros [t [r k]].
  exact (same_bwd (steps_same r) (canonical_wh k)).
Qed.

Corollary steps_pi e A D : Wh e (HPi A D) <-> Steps e (VForallE A D).
Proof.
  rewrite wh_iff_steps. cbn [Canonical].
  split; [intros [t [k ->]]; exact k|intro r; now exists (VForallE A D)].
Qed.

Corollary steps_tag e p : Wh e (HTag p) <-> Steps e (VApp C p).
Proof.
  rewrite wh_iff_steps. cbn [Canonical].
  split; [intros [t [k ->]]; exact k|intro r; now exists (VApp C p)].
Qed.

Print Assumptions canonical_wh.
Print Assumptions steps_left.
Print Assumptions steps_major.
Print Assumptions wh_steps.
Print Assumptions eliminate_wh.
Print Assumptions step_same.
Print Assumptions steps_same.
Print Assumptions wh_iff_steps.
Print Assumptions steps_pi.
Print Assumptions steps_tag.
