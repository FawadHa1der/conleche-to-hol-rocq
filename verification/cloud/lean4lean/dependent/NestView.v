(** Strengthen the PER observation from SepSite so that stuck target
    variables carry a spine of judgmentally equal arguments. We require
    identical neutral results after applying an arbitrary further spine
    for closure under application. No converse weakening is used. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Export SepCancel NestSpine.
From Joint Require Import NestHeads StratEndpoints Subject.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition NWh x n := Neutral n /\ VWHRedS venv_empty 0 vpat_empty [] x n.

Lemma nwh_unique x n n' : NWh x n -> NWh x n' -> n = n'.
Proof.
  intros [hn h] [hn' k]. exact (VWHRedS_empty_determ h (neutral_normal hn)
     k (neutral_normal hn')).
Qed.

Lemma nwh_headless x n : NWh x n -> Headless x.
Proof.
  intros [hn h] k w. apply (@neutral_no_wh n hn k).
  clear hn. induction h as [|y z _ ih step]; [exact w|].
  clear w. revert ih. induction step as [f f' arg step IHstep| | A e arg|]; intros ih.
  - assert (hs : SepMachine.Same f f').
    { clear ih IHstep. induction step.
      - now apply SepMachine.same_app.
      - exfalso. eapply VIsMajorPremise_vpat_empty; eassumption.
      - apply SepMachine.same_beta.
      - contradiction. }
    exact (same_fwd (SepMachine.same_app arg hs) ih).
  - exfalso. eapply VIsMajorPremise_vpat_empty; eassumption.
  - exact (same_fwd (SepMachine.same_beta A e arg) ih).
  - contradiction.
Qed.

Definition Same x y :=
  SepMachine.Same x y /\
  forall args n, NWh (fold_left VApp args x) n <-> NWh (fold_left VApp args y) n.

Lemma same_refl x : Same x x.
Proof. split; [apply SepMachine.same_refl|intros; reflexivity]. Qed.

Lemma same_sym x y : Same x y -> Same y x.
Proof. intros [h k]. split; [now apply SepMachine.same_sym|intros; symmetry; apply k]. Qed.

Lemma same_app x y a : Same x y -> Same (VApp x a) (VApp y a).
Proof.
  intros [h k]. split; [now apply SepMachine.same_app|].
  intros args n. exact (k (a :: args) n).
Qed.

Lemma nwh_step x y n : VWHRed venv_empty 0 vpat_empty [] x y ->
  (NWh x n <-> NWh y n).
Proof.
  intro step. split.
  - intros [hn h]. split; [exact hn|].
    destruct (VRTC_to_hd h) as [|p q r s k].
    + exfalso. exact (neutral_normal hn step).
    + pose proof (VWHRed_empty_determ step s). subst. exact (VRTC_of_hd k).
  - intros [hn h]. exact (conj hn (VRTC_head step h)).
Qed.

Lemma same_beta A b x : Same (VApp (VLam A b) x) (vinst0 b x).
Proof.
  split; [apply SepMachine.same_beta|]. intros args n. apply nwh_step.
  generalize (VWHR_beta (env := venv_empty) (U := 0) (Pat := vpat_empty) [] A b x).
  generalize (VApp (VLam A b) x), (vinst0 b x).
  induction args as [|a args ih]; intros f g step; [exact step|].
  apply ih. now apply VWHR_app.
Qed.

Lemma same_nwh x y n : Same x y -> NWh x n -> NWh y n.
Proof. intros [_ h]. exact (proj1 (h [] n)). Qed.

Definition Mirror W x y :=
  exists p q, NWh x p /\ NWh y q /\ SpineEq (arity W) (target W) p q.

Lemma mirror_var {W} i : Mirror W (VBVar i) (VBVar i).
Proof.
  exists (VBVar i), (VBVar i). repeat split; constructor.
Qed.

Lemma mirror_app {W f g x y A} :
  Mirror W f g -> eqw W x y A -> Mirror W (VApp f x) (VApp g y).
Proof.
  intros [p [q [[np rp] [[nq rq] sp]]]] h.
  exists (VApp p x), (VApp q y). split.
  - exact (conj (neu_app _ np) (VWHRedS_app _ rp)).
  - split; [exact (conj (neu_app _ nq) (VWHRedS_app _ rq))|].
    exact (spine_app sp (ex_intro _ _ h)).
Qed.

Lemma spine_sym U G p q : SpineEq U G p q -> SpineEq U G q p.
Proof.
  induction 1; [constructor|]. apply spine_app; [assumption|].
  destruct H0 as [A h]. exists A. now apply VDF_symm.
Qed.

Lemma spine_retype U G p q T :
  VCtxWF venv_empty U G -> SpineEq U G p q ->
  VHasType venv_empty U G p T -> VIsDefEq venv_empty U G p q T.
Proof.
  intros wg sp. revert T. induction sp; intros T ty; [exact ty|].
  destruct (VHasType_app_inv VEnvWF_empty wg ty) as [A [B [hf ha]]].
  destruct H as [C h].
  exact (strat_retype VEnvWF_empty strat_empty_sorts empty_sorted_pi wg ty
    (VDF_appDF (IHsp _ hf) (strat_retype VEnvWF_empty strat_empty_sorts empty_sorted_pi
                               wg ha h))).
Qed.

Lemma spine_trans U G p q r :
  VCtxWF venv_empty U G -> SpineEq U G p q -> SpineEq U G q r -> SpineEq U G p r.
Proof.
  intros wg sp. revert r. induction sp as [i|f g a b sx ih [T h]];
    intros r k; inversion k; subst.
  - constructor.
  - apply spine_app; [now apply ih|].
    match goal with d : VIsDefEqU _ _ _ b _ |- _ =>
      destruct d as [T' h']
    end.
    exists T. exact (VDF_trans h (strat_retype VEnvWF_empty strat_empty_sorts
                                      empty_sorted_pi wg (VIsDefEq_refl_r h) h')).
Qed.

Lemma mirror_sym W x y : Mirror W x y -> Mirror W y x.
Proof.
  intros [p [q [h [k sp]]]]. exists q, p. exact (conj k (conj h (spine_sym sp))).
Qed.

Lemma mirror_trans W x y z : Mirror W x y -> Mirror W y z -> Mirror W x z.
Proof.
  intros [p [q [h [k sp]]]] [q' [r [l [m sq]]]]. pose proof (nwh_unique k l). subst.
  exists p, r. exact (conj h (conj m (spine_trans (site_wf W) sp sq))).
Qed.

Lemma mirror_wh W x y x' y' :
  Same x x' -> Same y y' -> Mirror W x y -> Mirror W x' y'.
Proof.
  intros a b [p [q [h [k sp]]]]. exists p,q.
  exact (conj (same_nwh a h) (conj (same_nwh b k) sp)).
Qed.

Definition Active W A :=
  exists n u, NWh A n /\ eqw W n n (VSort u) /\ evaluates W u <> 0.

Definition SaysZero W A :=
  exists u, eqw W A A (VSort u) /\ evaluates W u = 0.

Lemma active_not_zero W A : Active W A -> SaysZero W A -> False.
Proof.
  intros [n [u [[hn red] [hu nz]]]] [v [hv z]].
  pose proof (subject_wh_star empty_sorted_pi (site_wf W)
    (VWHRedS_vpat_empty_ctx_irrel venv_empty (arity W) (target W) red) hv) as ht.
  apply nz. unfold evaluates. rewrite (strat_empty_sort_unique (site_wf W) hu (VIsDefEq_refl_r ht) (values W)).
  exact z.
Qed.

Lemma active_mirror W A B : Mirror W A B -> Active W A -> Active W B.
Proof.
  intros [p [q [h [k sp]]]] [n [u [l [hu nz]]]]. pose proof (nwh_unique l h). subst.
  exists q, u. exact (conj k (conj
    (VIsDefEq_refl_r (spine_retype (site_wf W) sp hu)) nz)).
Qed.

Definition stuckRel W A : Rel := fun x y => Active W A -> Mirror W x y.

Lemma active_wh W A B : Same A B -> Active W A -> Active W B.
Proof.
  intros h [n [u [l r]]]. exists n,u. exact (conj (same_nwh h l) r).
Qed.

Lemma stuck_wh W A B : Same A B -> Ext (stuckRel W A) (stuckRel W B).
Proof.
  intros h x y. split; intros r k; apply r; eauto using active_wh, same_sym.
Qed.

Lemma stuck_mirror W A B : Mirror W A B -> Ext (stuckRel W A) (stuckRel W B).
Proof.
  intros h x y. split; intros r k; apply r; eauto using active_mirror, mirror_sym.
Qed.

Record PER (R : Rel) : Prop := {
  per_sym : forall x y, R x y -> R y x;
  per_trans : forall x y z, R x y -> R y z -> R x z;
  per_wh : forall x x' y y', Same x x' -> Same y y' -> R x y -> R x' y'
}.

Lemma per_left (R : Rel) x y : PER R -> R x y -> R x x.
Proof. intros P H. eapply per_trans; [apply P|apply H|eapply per_sym; eauto]. Qed.

Lemma per_right (R : Rel) x y : PER R -> R x y -> R y y.
Proof. intros P H. eapply per_left; [apply P|eapply per_sym; eauto]. Qed.

Lemma per_ext R T : PER R -> Ext R T -> PER T.
Proof.
  intros P E. constructor.
  - intros x y H; apply E. eapply per_sym; [apply P|apply E; exact H].
  - intros x y z H K; apply E. eapply per_trans with (y:=y);
      [apply P|apply E; exact H|apply E; exact K].
  - intros x x' y y' X Y H; apply E. eapply per_wh;
      [apply P|apply X|apply Y|apply E; exact H].
Qed.

Lemma per_full : PER full.
Proof. constructor; unfold full; auto. Qed.

Lemma per_stuck W A : PER (stuckRel W A).
Proof.
  constructor; unfold stuckRel.
  - intros x y h k. exact (mirror_sym (h k)).
  - intros x y z h r k. exact (mirror_trans (h k) (r k)).
  - intros x x' y y' f g h k. exact (mirror_wh f g (h k)).
Qed.

Definition tracks W P Q :=
  SepSite.tracks W P Q /\ (Headless P -> Mirror W P Q).

Lemma tracks_sym W P Q : tracks W P Q -> tracks W Q P.
Proof.
  intros [h r]. split; [exact (SepSite.tracks_sym h)|].
  intro k. apply mirror_sym, r. apply (proj1 (proj2 (proj2 h))). exact k.
Qed.

Lemma tracks_trans W P Q R : tracks W P Q -> tracks W Q R -> tracks W P R.
Proof.
  intros [h k] [l m]. split; [exact (SepSite.tracks_trans h l)|].
  intro s. apply (mirror_trans (k s)). apply m. apply (proj1 (proj2 (proj2 h))). exact s.
Qed.

Lemma tracks_wh W P P' Q Q' :
  Same P P' -> Same Q Q' -> tracks W P Q -> tracks W P' Q'.
Proof.
  intros h k [v m]. split; [exact (SepSite.tracks_wh (proj1 h) (proj1 k) v)|].
  intro s. apply (mirror_wh h k), m. apply (headless_wh (proj1 h)). exact s.
Qed.

Lemma tracks_sort W u v : evaluates W u = evaluates W v ->
  tracks W (VSort u) (VSort v).
Proof.
  intro h. split; [exact (SepSite.tracks_sort h)|]. intro k. exfalso. eapply k. constructor.
Qed.

Lemma tracks_pi W A B C D : sw W A C -> exten W A B D ->
  tracks W (VForallE A B) (VForallE C D).
Proof.
  intros h k. split; [exact (SepSite.tracks_pi h k)|]. intro f. exfalso. eapply f. constructor.
Qed.

Lemma tracks_mirror W P Q : Mirror W P Q -> tracks W P Q.
Proof.
  intro h. split; [|auto]. destruct h as [p [q [u [v _]]]].
  exact (tracks_headless (nwh_headless u) (nwh_headless v)).
Qed.

Print Assumptions spine_retype.
Print Assumptions mirror_trans.
Print Assumptions active_not_zero.
Print Assumptions tracks_mirror.
