(** Open arrow programs with a separate tree on every lambda. All
    annotations and the output share a leaf assignment in the ambient
    context. A binder shifts that assignment, leaving the free leaves
    available inside its body. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction Universal WeakHead StrengthClosed
  StratChain StratGeneric GenericProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).

Definition shift_leaves (p : nat -> VExpr) i := vlift (p i).
Fixpoint labelled (p : nat -> VExpr) (t : tm tree) : VExpr :=
  match t with
  | var i => VBVar i
  | lam a b => VLam (read_tree p a) (labelled (shift_leaves p) b)
  | app f x => VApp (labelled p f) (labelled p x)
  end.

(** Each program variable denotes a proof. Its proposition may depend
    on the context and can differ from the proposition at any other slot. *)
Definition proof_slots E U G n :=
  forall i, i < n -> exists P, VHasType E U G (VBVar i) P /\ VHasType E U G P prop.

Definition labelled_programs E :=
  forall U G n t p T, VCtxWF E U G -> proof_slots E U G n -> Arrows.scoped n t ->
  (forall i, VHasType E U G (p i) prop) ->
  VHasType E U G (labelled p t) (read_tree p T).

Lemma extend_slots {E U G A n} :
  VEnvWF E -> VHasType E U G A prop -> proof_slots E U G n ->
  proof_slots E U (A :: G) (S n).
Proof.
  intros wf a slots [|i] lt.
  - exists (vlift A). split; [apply VDF_bvar; constructor|].
    exact (VIsDefEq_weak A (VEnvWF_closed wf) a).
  - destruct (slots i (proj2 (Nat.succ_lt_mono _ _) lt)) as [P [x p]].
    exists (vlift P). split.
    + exact (VIsDefEq_weak A (VEnvWF_closed wf) x).
    + exact (VIsDefEq_weak A (VEnvWF_closed wf) p).
Qed.

Lemma labelled_bottom {E} (wf : VEnvWF E) (paths : prop_paths E) U t :
  forall G n p, VCtxWF E U G -> proof_slots E U G n -> Arrows.scoped n t ->
  (forall i, VHasType E U G (p i) prop) -> VHasType E U G (labelled p t) strat_bottom.
Proof.
  induction t as [i|a b ih|f ih x jh]; intros G n p wg slots sc hp;
    pose proof (strat_bottom_typed E U G) as bot; cbn [labelled].
  - destruct (slots i sc) as [P [x ty]]. exact (cast_apply (paths U G _ _ wg ty bot) x).
  - pose proof (tree_forms a wf hp) as ty.
    pose proof (@strat_prop_product E U _ _ _ _ VLZero I ty
      (strat_bottom_typed E U _)) as funty.
    refine (cast_apply (paths U G _ _ wg funty bot) (VHasType_lam ty
      (ih _ (S n) (shift_leaves p) (strat_cons wg ty) (extend_slots wf ty slots) sc _))).
    intro i. exact (VIsDefEq_weak _ (VEnvWF_closed wf) (hp i)).
  - destruct sc as [l r].
    pose proof (@strat_prop_product E U _ _ _ _ VLZero I bot
      (strat_bottom_typed E U _)) as funty.
    exact (VHasType_app (cast_apply (paths U G _ _ wg bot funty) (ih G n p wg slots l hp))
      (jh G n p wg slots r hp)).
Qed.

(** To recover the identity test, give the binder and output different
    leaves. The output leaf names the ambient proposition. *)
Theorem labelled_iff_identity E :
  VEnvWF E -> (labelled_programs E <-> identity_test E).
Proof.
  intro wf. split.
  - intro all. set (p := fun i => match i with 0 => strat_bottom | S _ => VBVar 0 end).
    assert (hp : forall i, VHasType E 0 [prop] (p i) prop).
    { intros [|i]; [apply strat_bottom_typed|apply VDF_bvar; vlk]. }
    refine (all 0 [prop] 0 (lam (leaf 0) (var 0)) p (leaf 1)
      (@strat_cons E 0 [] _ _ I (VHasType_sort E 0 [] VLZero I)) _ (le_n 1) hp).
    intros i lt. lia.
  - intros test U G n t p T wg slots sc hp.
    pose proof (identity_paths wf test) as paths.
    exact (cast_apply (paths U G _ _ wg (strat_bottom_typed E U G) (tree_forms T wf hp))
      (labelled_bottom wf paths wg slots sc hp)).
Qed.

Theorem labelled_iff_universal E :
  VEnvWF E -> (labelled_programs E <-> universal_programs E).
Proof. intro wf. rewrite (labelled_iff_identity wf). symmetry. apply universal_iff_identity, wf. Qed.

(** Operations on the target act on each free leaf. Pointwise hypotheses
    avoid any need to equate assignment functions. *)
Lemma tree_lift a d p q :
  (forall i, q i = vliftN 1 d (p i)) ->
  read_tree q a = vliftN 1 d (read_tree p a).
Proof.
  intro h. induction a; cbn [read_tree vliftN]; [apply h|].
  rewrite IHa1, IHa2. f_equal. symmetry. exact (@vliftN_comm _ 1 1 d 0 (Nat.le_0_l d)).
Qed.

Lemma tree_sub a d p q y :
  (forall i, q i = vinst (p i) y d) ->
  read_tree q a = vinst (read_tree p a) y d.
Proof.
  intro h. induction a; cbn [read_tree vinst]; [apply h|].
  now rewrite IHa1, IHa2, vinst_vlift_succ.
Qed.

Lemma labelled_lift t : forall d p q,
  (forall i, q i = vliftN 1 d (p i)) ->
  labelled q (lift d t) = vliftN 1 d (labelled p t).
Proof.
  induction t; intros d p q h; cbn [labelled lift vliftN].
  - unfold vliftVar. rewrite Nat.ltb_antisym. destruct (Nat.leb d i); reflexivity.
  - rewrite (tree_lift a h). f_equal. apply IHt.
    intro i. unfold shift_leaves. rewrite h. symmetry.
    exact (@vliftN_comm _ 1 1 d 0 (Nat.le_0_l d)).
  - now rewrite (IHt1 d p q h), (IHt2 d p q h).
Qed.

Lemma labelled_sub t : forall d p q x y,
  (forall i, q i = vinst (p i) y d) -> labelled q x = vliftN d 0 y ->
  labelled q (sub d x t) = vinst (labelled p t) y d.
Proof.
  induction t; intros d p q x y h e; cbn [labelled sub vinst].
  - unfold vinstVar. destruct (Nat.eqb i d) eqn:eq.
    + apply Nat.eqb_eq in eq. subst i. now rewrite Nat.ltb_irrefl.
    + apply Nat.eqb_neq in eq. destruct (Nat.ltb_spec i d), (Nat.ltb_spec d i);
        try reflexivity; lia.
  - rewrite (tree_sub a h). f_equal. apply IHt.
    + intro i. unfold shift_leaves. now rewrite vinst_vlift_succ, h.
    + rewrite (labelled_lift x (d:=0) (p:=q) (q:=shift_leaves q) (fun _ => eq_refl)).
      now rewrite e, vliftN_comp.
  - now rewrite (IHt1 d p q x y h e), (IHt2 d p q x y h e).
Qed.

Lemma labelled_beta p b x :
  labelled p (sub 0 x b) = vinst0 (labelled (shift_leaves p) b) (labelled p x).
Proof.
  apply labelled_sub.
  - intro i. symmetry. apply vinst0_vlift.
  - now rewrite vliftN_zero.
Qed.

Theorem labelled_step E U pat t u :
  Arrows.step t u -> forall G p, VParRedT E U pat G (labelled p t) (labelled p u).
Proof.
  induction 1; intros G p; cbn [labelled].
  - rewrite labelled_beta. apply VPRT_beta; apply VParRedT_refl.
  - apply VPRT_lam; [apply VParRedT_refl|auto].
  - apply VPRT_app; [auto|apply VParRedT_refl].
  - apply VPRT_app; [apply VParRedT_refl|auto].
Qed.

(** A leaf can itself reduce and different trees may read as the same
    expression. Weak-head evaluation never visits those annotations.
    The exact image therefore quantifies over the source successor. *)
Inductive labelled_wh : tm tree -> tm tree -> Prop :=
| labelled_head a b x : labelled_wh (app (lam a b) x) (sub 0 x b)
| labelled_spine f g x : labelled_wh f g -> labelled_wh (app f x) (app g x).

Lemma labelled_no_match p t :
  forall pat ls m, ~ VPatternMatches pat (labelled p t) ls m.
Proof.
  induction t; intros [] ls m; cbn [labelled VPatternMatches]; try tauto.
  - intros [a _]. exact (IHt1 _ _ _ a).
  - intros [_ a]. exact (IHt1 _ _ _ a).
Qed.

Lemma labelled_forward E U pat G p t u :
  labelled_wh t u -> VWHRed E U pat G (labelled p t) (labelled p u).
Proof.
  induction 1; cbn [labelled].
  - rewrite labelled_beta. apply VWHR_beta.
  - now apply VWHR_app.
Qed.

Lemma labelled_reflect E U pat G p x y :
  VWHRed E U pat G x y ->
  forall t, x = labelled p t -> exists u, labelled_wh t u /\ labelled p u = y.
Proof.
  induction 1 as [f g x _ ih|f a b major _ _|A b x|pt r e m1 m2 _ pm _].
  - intros [i|a k|m n] h; cbn [labelled] in h; try discriminate.
    injection h as h; subst. destruct (ih m eq_refl) as [u [s <-]].
    exists (app u n). split; [now apply labelled_spine|reflexivity].
  - intros [i|a' k|m n] h; cbn [labelled] in h; try discriminate.
    injection h as h; subst.
    destruct major as [q [_ [q1 [_ [_ [ls [env match1]]]]]]].
    exfalso. exact (labelled_no_match match1).
  - intros [i|a k|[i|a k|m n] z] h; cbn [labelled] in h; try discriminate.
    injection h as h; subst. eexists. split; [apply labelled_head|apply labelled_beta].
  - intros t ->. exfalso. exact (labelled_no_match pm).
Qed.

Theorem labelled_wh_image E U pat G p t q :
  VWHRedS E U pat G (labelled p t) q <->
  exists u, VRTClosure labelled_wh t u /\ labelled p u = q.
Proof.
  split.
  - induction 1 as [|x z _ [v [r <-]] h].
    + exists t. split; [exact VRTC_rfl|reflexivity].
    + destruct (labelled_reflect (p:=p) h (t:=v) eq_refl) as [u [s eq]].
      exists u. split; [exact (VRTC_tail r s)|exact eq].
  - intros [u [r <-]]. induction r as [|v w _ ih h]; [exact VRTC_rfl|].
    exact (VRTC_tail ih (labelled_forward E U pat G p h)).
Qed.

Definition forget (t : tm tree) := label (fun _ => tt) t.

Lemma forget_wh t u : labelled_wh t u -> wh_step (forget t) (forget u).
Proof.
  unfold forget. induction 1; cbn [label].
  - rewrite sub_map. apply wh_beta.
  - now apply wh_app.
Qed.

Lemma forget_reflect x y : wh_step x y ->
  forall t, x = forget t -> exists u, labelled_wh t u /\ forget u = y.
Proof.
  unfold forget. induction 1.
  - intros [i|a k|[i|a k|m n] z] h; cbn [label] in h; try discriminate.
    injection h as h; subst. eexists. split; [apply labelled_head|apply sub_map].
  - intros [i|a k|m n] h; cbn [label] in h; try discriminate.
    injection h as h; subst. destruct (IHwh_step m eq_refl) as [u [s <-]].
    exists (app u n). split; [now apply labelled_spine|reflexivity].
Qed.

Lemma forget_image t q :
  VRTClosure wh_step (forget t) q <->
  exists u, VRTClosure labelled_wh t u /\ forget u = q.
Proof.
  split.
  - induction 1 as [|x z _ [v [r <-]] h].
    + exists t. split; [exact VRTC_rfl|reflexivity].
    + destruct (forget_reflect h (t:=v) eq_refl) as [u [s eq]].
      exists u. split; [exact (VRTC_tail r s)|exact eq].
  - intros [u [r <-]]. induction r as [|v w _ ih h]; [exact VRTC_rfl|].
    exact (VRTC_tail ih (forget_wh h)).
Qed.

Theorem labelled_whnf E U pat G p t :
  (forall u, ~ wh_step (forget t) u) <-> VWHNF E U pat G (labelled p t).
Proof.
  split.
  - intros normal q h. destruct (labelled_reflect (p:=p) h (t:=t) eq_refl) as [u [s _]].
    exact (normal _ (forget_wh s)).
  - intros normal q h. destruct (forget_reflect h (t:=t) eq_refl) as [u [s _]].
    exact (normal _ (labelled_forward E U pat G p s)).
Qed.

Theorem labelled_halts E U pat G p t :
  wh_halts (forget t) <-> target_halts E U pat G (labelled p t).
Proof.
  split.
  - intros [q [r n]]. apply forget_image in r. destruct r as [u [r <-]].
    exists (labelled p u). rewrite <- labelled_whnf, labelled_wh_image.
    split; [now exists u|exact n].
  - intros [q [r n]]. apply labelled_wh_image in r. destruct r as [u [r <-]].
    exists (forget u). rewrite forget_image. split; [now exists u|].
    exact (proj2 (labelled_whnf E U pat G p u) n).
Qed.

Print Assumptions extend_slots.
Print Assumptions labelled_bottom.
Print Assumptions labelled_iff_identity.
Print Assumptions labelled_iff_universal.
Print Assumptions tree_lift.
Print Assumptions tree_sub.
Print Assumptions labelled_lift.
Print Assumptions labelled_sub.
Print Assumptions labelled_beta.
Print Assumptions labelled_step.
Print Assumptions labelled_no_match.
Print Assumptions labelled_forward.
Print Assumptions labelled_reflect.
Print Assumptions labelled_wh_image.
Print Assumptions forget_wh.
Print Assumptions forget_reflect.
Print Assumptions forget_image.
Print Assumptions labelled_whnf.
Print Assumptions labelled_halts.
