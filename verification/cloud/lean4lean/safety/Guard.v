(** Weak-head evaluation of a guard followed by an arbitrary expression.
    The guard is a closed source program which can return only I. The
    second argument need not be constant-free, or even typable. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain
  StratGeneric Spectrum Universal Diagonal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition returns_I t := wh_halts t -> VRTClosure wh_step t identity.
Definition guard t x := VApp (render t) x.

Lemma guard_return E U pat G t x :
  VRTClosure wh_step t identity -> VWHRedS E U pat G (guard t x) x.
Proof.
  intro r. refine (VRTC_tail (VWHRedS_app x
    (proj2 (weak_head_image E U pat G t _) (ex_intro _ identity (conj r eq_refl)))) _).
  pose proof (@VWHR_beta E U pat G strat_bottom (VBVar 0) x) as h.
  change (VWHRed E U pat G (guard identity x) (vliftN 0 0 x)) in h.
  now rewrite vliftN_zero in h.
Qed.

Lemma only_return t u :
  returns_I t -> VRTClosure wh_step t u -> (forall v, ~ wh_step u v) -> u = identity.
Proof.
  intros ret reach stop.
  pose proof (ret (ex_intro _ u (conj reach stop))) as r.
  apply render_inj.
  eapply (@VWHRedS_vpat_empty_determ venv_empty 0 [] (render t)).
  - apply weak_head_image. now exists u.
  - now apply whnf_exact.
  - apply weak_head_image. now exists identity.
  - apply identity_normal.
Qed.

(** A pattern for an application would have to match its operator. *)
Lemma guard_next E U pat G t u x z :
  returns_I t -> VRTClosure wh_step t u -> VWHRed E U pat G (guard u x) z ->
  (exists v, VRTClosure wh_step t v /\ guard v x = z) \/
  (wh_halts t /\ z = x).
Proof.
  intros ret reach r. unfold guard in r.
  inversion r as [f f' a step|f a a' major _|A b a|p rule e m n _ pm _]; subst.
  - destruct (wh_reflect step (t:=u) eq_refl) as [v [s <-]].
    left. exists v. exact (conj (VRTC_tail reach s) eq_refl).
  - exfalso. exact (constant_free_no_major (render_free u) major).
  - assert (stop : forall v, ~ wh_step u v).
    { apply (proj2 (whnf_exact venv_empty 0 vpat_empty [] u)).
      match goal with h : _ = render u |- _ => rewrite <- h
                    | h : render u = _ |- _ => rewrite h end. apply VWHNF_lam. }
    right. split; [exact (ex_intro _ u (conj reach stop))|].
    pose proof (only_return ret reach stop) as eq. subst u.
    cbn [render identity] in *.
    match goal with h : VLam _ _ = VLam _ _ |- _ => injection h; intros; subst end.
    apply vliftN_zero.
  - exfalso. destruct p; cbn in pm; try contradiction.
    exact (constant_free_no_match (render_free u) (proj1 pm)).
    exact (constant_free_no_match (render_free u) (proj2 pm)).
Qed.

Theorem guard_paths E U pat G t x z :
  returns_I t ->
  (VWHRedS E U pat G (guard t x) z <->
   (exists u, VRTClosure wh_step t u /\ guard u x = z) \/
   (wh_halts t /\ VWHRedS E U pat G x z)).
Proof.
  intro ret. split.
  - induction 1 as [|y z _ [[u [r <-]]|[h p]] step].
    + left. exists t. exact (conj VRTC_rfl eq_refl).
    + destruct (guard_next ret r step) as [res|[h ->]].
      * now left.
      * right. exact (conj h VRTC_rfl).
    + right. exact (conj h (VRTC_tail p step)).
  - intros [[u [r <-]]|[h p]].
    + apply VWHRedS_app. apply weak_head_image. now exists u.
    + exact (VRTC_trans (guard_return E U pat G x (ret h)) p).
Qed.

Theorem guard_typed E U G t x P :
  VEnvWF E -> at_number E 1 -> VCtxWF E U G -> Arrows.scoped 0 t ->
  VHasType E U G P (VSort VLZero) -> VHasType E U G x P ->
  VHasType E U G (guard t x) P.
Proof.
  intros wf one wg sc p tx. exact (closed_application wf one wg p
    (render_prop wf one wg sc p) tx).
Qed.

Definition reaches E U pat G (bad : VExpr -> Prop) e :=
  exists z, VWHRedS E U pat G e z /\ bad z.

(** For predicates that exclude all proofs of P, only evaluation
    *inside* the supplied argument can witness an error. *)
Theorem guard_reaches E U pat G t x P bad :
  VEnvWF E -> at_number E 1 -> VCtxWF E U G -> Arrows.scoped 0 t ->
  returns_I t -> VHasType E U G P (VSort VLZero) -> VHasType E U G x P ->
  (forall y, VHasType E U G y P -> ~ bad y) ->
  (reaches E U pat G bad (guard t x) <-> wh_halts t /\ reaches E U pat G bad x).
Proof.
  intros wf one wg sc ret p tx apart. split.
  - intros [z [r hit]]. apply (guard_paths _ _ _ _ _ _ ret) in r.
    destruct r as [[u [s <-]]|[h path]]; [|exact (conj h (ex_intro _ z (conj path hit)))].
    assert (q : VWHRedS E U pat G (render t) (render u)).
    { apply weak_head_image. now exists u. }
    destruct (wh_scoped sc q) as [v [sv eq]]. apply render_inj in eq. subst v.
    exfalso. exact (apart _ (guard_typed wf one wg sv p tx) hit).
  - intros [h [z [r hit]]]. exists z. split; [|exact hit].
    exact (VRTC_trans (guard_return E U pat G x (ret h)) r).
Qed.

Print Assumptions guard_return.
Print Assumptions only_return.
Print Assumptions guard_next.
Print Assumptions guard_paths.
Print Assumptions guard_typed.
Print Assumptions guard_reaches.
