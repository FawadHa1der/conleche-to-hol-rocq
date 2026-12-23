(** Exact raw evaluation, even in the presence of arbitrary pattern rules.
    A match always follows the function spine to a constant. Neither the
    programs nor their fixed annotations contain any constant, so on this
    image no extra rule or major-premise reduction can fire. *)
From LeanPort Require Import SemanticModel DeclarativeTyping PatternConfluence.
From Joint Require Import Arrows Reduction.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint constant_free (e : VExpr) : Prop :=
  match e with
  | VConst _ _ => False
  | VBVar _ | VSort _ => True
  | VApp a b | VLam a b | VForallE a b => constant_free a /\ constant_free b
  end.

Lemma render_free t : constant_free (render t).
Proof. induction t; simpl; tauto. Qed.

Lemma constant_free_no_match e : constant_free e ->
  forall p ls m, ~ VPatternMatches p e ls m.
Proof.
  induction e; intros free [] ls m; simpl in *; try tauto.
  - intros [a _]. exact (IHe1 (proj1 free) _ _ _ a).
  - intros [_ a]. exact (IHe1 (proj1 free) _ _ _ a).
Qed.

Lemma constant_free_no_major e pat :
  constant_free e -> ~ VIsMajorPremise pat e.
Proof.
  intros free [p [_ [p1 [_ [_ [ls [m match1]]]]]]].
  exact (constant_free_no_match free match1).
Qed.

Lemma pure_parallel E U pat G e y :
  VParRedT E U pat G e y -> constant_free e -> VParRedT E U vpat_empty G e y.
Proof.
  induction 1; simpl; intros h; try contradiction; try constructor; try tauto.
  - exfalso. eapply constant_free_no_match; eassumption.
Qed.

Local Abbreviation steps := (VRTClosure (@Arrows.step unit)).

Theorem all_parallel_image E U pat G t q :
  VParRedTS E U pat G (render t) q <->
  exists u, steps t u /\ render u = q.
Proof.
  split.
  - induction 1 as [|p z _ [v [r <-]] h].
    + exists t. split; [exact VRTC_rfl|reflexivity].
    + destruct (parallel_reflect (pure_parallel h (render_free v)) (t:=v) eq_refl)
        as [u [s eq]].
      exists u. split; [exact (VRTC_trans r s)|exact eq].
  - intros [u [r <-]]. induction r as [|v w _ ih h]; [exact VRTC_rfl|].
    exact (VRTC_tail ih (render_step E U pat h G)).
Qed.

Theorem all_parallel_exact E U pat G t u :
  steps t u <-> VParRedTS E U pat G (render t) (render u).
Proof.
  rewrite all_parallel_image. split; [now exists u|].
  intros [v [r h]]. now rewrite <- (render_inj h).
Qed.

(** Call by name. Only the operator reduces before a root contraction. *)
Inductive wh_step : tm unit -> tm unit -> Prop :=
| wh_beta b x : wh_step (app (lam tt b) x) (sub 0 x b)
| wh_app f g x : wh_step f g -> wh_step (app f x) (app g x).

Lemma render_wh E U pat G t u :
  wh_step t u -> VWHRed E U pat G (render t) (render u).
Proof.
  induction 1; cbn [render].
  - rewrite render_beta. apply VWHR_beta.
  - now apply VWHR_app.
Qed.

Lemma wh_reflect E U pat G p q :
  VWHRed E U pat G p q ->
  forall t, p = render t -> exists u, wh_step t u /\ render u = q.
Proof.
  induction 1 as [f g x _ ih|f a b major _ _|A b x|p r e m1 m2 _ pm _].
  - intros [i|[] k|m n] h; cbn [render] in h; try discriminate.
    injection h as h; subst.
    destruct (ih m eq_refl) as [u [s <-]].
    exists (app u n). split; [now apply wh_app|reflexivity].
  - intros [i|[] k|m n] h; cbn [render] in h; try discriminate.
    injection h as h; subst. exfalso.
    exact (constant_free_no_major (render_free m) major).
  - intros [i|[] k|[i|[] k|m n] a] h; cbn [render] in h; try discriminate.
    injection h as h; subst. eexists. split; [apply wh_beta|apply render_beta].
  - intros t ->. exfalso. exact (constant_free_no_match (render_free t) pm).
Qed.

Theorem weak_head_exact E U pat G t u :
  wh_step t u <-> VWHRed E U pat G (render t) (render u).
Proof.
  split; [apply render_wh|]. intro h.
  destruct (wh_reflect h (t:=t) eq_refl) as [v [s eq]].
  now rewrite <- (render_inj eq).
Qed.

Theorem weak_head_image E U pat G t q :
  VWHRedS E U pat G (render t) q <->
  exists u, VRTClosure wh_step t u /\ render u = q.
Proof.
  split.
  - induction 1 as [|p z _ [v [r <-]] h].
    + exists t. split; [exact VRTC_rfl|reflexivity].
    + destruct (wh_reflect h (t:=v) eq_refl) as [u [s eq]].
      exists u. split; [exact (VRTC_tail r s)|exact eq].
  - intros [u [r <-]]. induction r as [|v w _ ih h]; [exact VRTC_rfl|].
    exact (VRTC_tail ih (render_wh E U pat G h)).
Qed.

Theorem whnf_exact E U pat G t :
  (forall u, ~ wh_step t u) <-> VWHNF E U pat G (render t).
Proof.
  split.
  - intros normal q h. destruct (wh_reflect h (t:=t) eq_refl) as [u [s _]].
    exact (normal u s).
  - intros normal u s. exact (normal _ (render_wh E U pat G s)).
Qed.

Definition wh_halts t :=
  exists u, VRTClosure wh_step t u /\ (forall v, ~ wh_step u v).

Definition target_halts E U pat G e :=
  exists q, VWHRedS E U pat G e q /\ VWHNF E U pat G q.

Theorem halts_exact E U pat G t :
  wh_halts t <-> target_halts E U pat G (render t).
Proof.
  split.
  - intros [u [r n]]. exists (render u). rewrite <- whnf_exact, weak_head_image.
    split; [now exists u|exact n].
  - intros [q [r n]]. apply weak_head_image in r. destruct r as [u [r <-]].
    exists u. split; [exact r|]. exact (proj2 (whnf_exact E U pat G u) n).
Qed.

Theorem all_omega_diverges E U pat G y :
  VWHRedS E U pat G (render omega) y -> ~ VWHNF E U pat G y.
Proof.
  intros path n. apply weak_head_image in path. destruct path as [u [r <-]].
  rewrite <- whnf_exact in n.
  refine (@omega_diverges E U G (render u) _ _).
  - apply weak_head_image. now exists u.
  - now apply whnf_exact.
Qed.

Print Assumptions render_free.
Print Assumptions constant_free_no_match.
Print Assumptions constant_free_no_major.
Print Assumptions pure_parallel.
Print Assumptions all_parallel_image.
Print Assumptions all_parallel_exact.
Print Assumptions render_wh.
Print Assumptions wh_reflect.
Print Assumptions weak_head_exact.
Print Assumptions weak_head_image.
Print Assumptions whnf_exact.
Print Assumptions halts_exact.
Print Assumptions all_omega_diverges.
