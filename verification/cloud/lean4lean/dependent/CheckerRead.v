(* SPDX-License-Identifier: Apache-2.0
   Canonical readback for the unified checker. The runtime's PureConstEnv
   boundary excludes projection and literal translations. In that fragment
   we can recover the actual structural translation from the input alone,
   including lets, locally bound variables, and named free variables. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes Checker SemanticModel
  DeclarativeTyping PatternConfluence CheckerSoundness InferSoundness
  VerifyExpr VerifyTypeChecker VerifyEnvironment.
From Joint Require Import CheckerGuarantee.
Import ListNotations.

Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint read_term (ps : list name) (L : VLCtx) (e : expr) : option VExpr :=
  match e with
  | EBVar i => option_map fst (vl_bvar L i)
  | EFVar n => option_map fst (vl_fvar L n)
  | ESort u => option_map VSort (vlevel_of_level ps u)
  | EConst c us => option_map (VConst c) (trLs ps us)
  | EApp f x =>
      match read_term ps L f, read_term ps L x with
      | Some g, Some y => Some (VApp g y)
      | _, _ => None
      end
  | ELam _ _ A b =>
      match read_term ps L A with
      | Some a => option_map (VLam a) (read_term ps (vl_push_lam L a) b)
      | None => None
      end
  | EPi _ _ A B =>
      match read_term ps L A with
      | Some a => option_map (VForallE a) (read_term ps (vl_push_lam L a) B)
      | None => None
      end
  | ELet _ A x b _ =>
      match read_term ps L A, read_term ps L x with
      | Some a, Some y => read_term ps (vl_push_let L a y) b
      | _, _ => None
      end
  | EMData x => read_term ps L x
  | EMVar _ | ELit _ | EProj _ _ _ => None
  end.

Lemma pure_no_nat env : PureConstEnv env -> core_nat_ready env = false.
Proof.
  intro p. unfold core_nat_ready.
  destruct (find_decl core_nat_name env) as [d|] eqn:h; [|reflexivity].
  specialize (p _ _ h). destruct (decl_kind_of d); contradiction || reflexivity.
Qed.

Lemma pure_no_string env : PureConstEnv env -> core_string_ready env = false.
Proof.
  intro p. unfold core_string_ready. rewrite (pure_no_nat p).
  destruct (find_decl core_char_of_nat env) as [c|]; [|reflexivity].
  destruct (find_decl core_string_of_list env) as [s|]; [|reflexivity].
  destruct (decl_kind_of c), (decl_kind_of s); try reflexivity.
  all: repeat match goal with k : primitive_kind |- _ => destruct k end; reflexivity.
Qed.

Lemma pure_no_proj env E U G n i s x t :
  PureConstEnv env -> VTrProj env E U G n i s x t -> False.
Proof.
  intros p h. destruct h.
  match goal with h : core_inductive _ _ = Some _ |- _ =>
    rewrite (PureConstEnv_no_ind _ p) in h; discriminate
  end.
Qed.

Lemma read_levels ps us vs : TrLevels ps us vs -> trLs ps us = Some vs.
Proof.
  induction 1; [reflexivity|]. simpl. unfold TrLevel in *. now rewrite H, IHTrLevels.
Qed.

(* Pure translations never inspect the executable declaration list.
   They DO inspect the declarative environment, monotonically. *)
Theorem pure_read env E ps L e x :
  PureConstEnv env -> VTrExprS env E ps L e x ->
  read_term ps L e = Some x /\
  forall env', VTrExprS env' E ps L e x.
Proof.
  intros p h. induction h;
    repeat match goal with h : _ /\ _ |- _ => destruct h end.
  - split; [cbn [read_term]; rewrite H; reflexivity|].
    intro. eapply VTrExprS_bvar; eassumption.
  - split; [cbn [read_term]; rewrite H; reflexivity|].
    intro. eapply VTrExprS_fvar; eassumption.
  - unfold TrLevel in H. split; [cbn [read_term]; rewrite H; reflexivity|].
    intro. constructor; assumption.
  - split; [cbn [read_term]; rewrite (read_levels H0); reflexivity|].
    intro. eapply VTrExprS_const; eassumption.
  - split; [cbn [read_term]; now repeat match goal with h: read_term _ _ _ = _ |- _ => rewrite h end|].
    intro. eapply VTrExprS_app; eauto.
  - split; [cbn [read_term]; now repeat match goal with h: read_term _ _ _ = _ |- _ => rewrite h end|].
    intro. eapply VTrExprS_lam; eauto.
  - split; [cbn [read_term]; now repeat match goal with h: read_term _ _ _ = _ |- _ => rewrite h end|].
    intro. eapply VTrExprS_pi; eauto.
  - split; [cbn [read_term]; now repeat match goal with h: read_term _ _ _ = _ |- _ => rewrite h end|].
    intro. eapply VTrExprS_let; eauto.
  - exfalso. eapply pure_no_proj; eassumption.
  - rewrite (pure_no_nat p) in H. discriminate.
  - rewrite (pure_no_string p) in H. discriminate.
  - split; [assumption|]. intro. constructor; auto.
Qed.

Corollary pure_translation_unique env env' E E' ps L e x y :
  PureConstEnv env -> PureConstEnv env' ->
  VTrExprS env E ps L e x -> VTrExprS env' E' ps L e y -> x = y.
Proof.
  intros p q hx hy. pose proof (proj1 (pure_read p hx)).
  pose proof (proj1 (pure_read q hy)). congruence.
Qed.

Definition ReadAt ps L e x E : Prop :=
  read_term ps L e = Some x /\ forall env', VTrExprS env' E ps L e x.

Lemma read_persistent ps L e x E E' :
  ReadAt ps L e x E -> venv_ordered E E' -> ReadAt ps L e x E'.
Proof.
  intros [hx px] ord. split; [exact hx|].
  intro. eapply VTrExprS_monotonic_env; [exact ord|apply px].
Qed.

Record ReadGuarantee (env : environment) (E : VEnv) : Prop := {
  read_infer : forall ps g L fuel e t,
    VTrCtx env E ps g L -> infer fuel env ps g e = Accept t ->
    exists x y, forall E', venv_ordered E E' ->
      ReadAt ps L e x E' /\ ReadAt ps L t y E' /\
      VHasType E' (length ps) (vl_ctx L) x y;
  read_check : forall ps g L fuel e t,
    VTrCtx env E ps g L -> check fuel env ps g e t = Accept tt ->
    exists x y u, forall E', venv_ordered E E' ->
      ReadAt ps L e x E' /\ ReadAt ps L t y E' /\
      VHasType E' (length ps) (vl_ctx L) y (VSort u) /\
      VHasType E' (length ps) (vl_ctx L) x y;
  read_defeq : forall ps g L fuel e t,
    VTrCtx env E ps g L -> check_defeq fuel env ps g e t = Accept tt ->
    exists x y T, forall E', venv_ordered E E' ->
      ReadAt ps L e x E' /\ ReadAt ps L t y E' /\
      VIsDefEq E' (length ps) (vl_ctx L) x y T
}.

Theorem read_guarantee env E :
  PureConstEnv env -> VEnvSound env E -> ReadGuarantee env E.
Proof.
  intros p sound. constructor; intros ps g L fuel e t ctx h.
  - destruct (literal_infer sound ctx h) as (x & y & a & b & xy).
    exists x, y. intros E' ord.
    split; [exact (read_persistent (pure_read p a) ord)|].
    split; [exact (read_persistent (pure_read p b) ord)|].
    exact (VEnvOrdered_preserve_VHasType ord xy).
  - destruct (literal_check sound ctx h) as (x & y & u & a & b & yu & xy).
    exists x, y, u. intros E' ord.
    split; [exact (read_persistent (pure_read p a) ord)|].
    split; [exact (read_persistent (pure_read p b) ord)|].
    split; [exact (VEnvOrdered_preserve_VHasType ord yu)|exact (VEnvOrdered_preserve_VHasType ord xy)].
  - destruct (literal_defeq sound ctx h) as (x & y & a & b & T & xy).
    exists x, y, T. intros E' ord.
    split; [exact (read_persistent (pure_read p a) ord)|].
    split; [exact (read_persistent (pure_read p b) ord)|].
    exact (VEnvOrdered_preserve_VIsDefEq ord xy).
Qed.

Print Assumptions pure_read.
Print Assumptions pure_translation_unique.
Print Assumptions read_persistent.
Print Assumptions read_guarantee.
