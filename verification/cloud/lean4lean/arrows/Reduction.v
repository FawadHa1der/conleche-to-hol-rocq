(** Operational correspondence with LeanPort. Raw programs can be open.
    The forward simulation tolerates arbitrary extra reduction rules.
    Exactness uses the empty pattern relation, independently of typing. *)
From Stdlib Require Import Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping PatternConfluence.
From Joint Require Import Arrows StratChain.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint render (t : tm unit) : VExpr :=
  match t with
  | var i => VBVar i
  | lam _ b => VLam strat_bottom (render b)
  | app f x => VApp (render f) (render x)
  end.

Lemma render_inj t u : render t = render u -> t = u.
Proof.
  revert u. induction t as [i|[] b ih|f p x q];
    intros [j|[] c|g y]; cbn [render]; try discriminate; injection 1; intros; f_equal; auto.
Qed.

Lemma render_lift t : forall d, render (lift d t) = vliftN 1 d (render t).
Proof.
  induction t; intro d; cbn [render lift vliftN].
  - unfold vliftVar. rewrite Nat.ltb_antisym. destruct (Nat.leb d i); reflexivity.
  - rewrite IHt. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
Qed.

(** The source lifts the replacement on crossing each lambda while LeanPort
    postpones all lifts until it encounters the index being replaced. *)
Lemma render_sub t : forall d x y,
  render x = vliftN d 0 y -> render (sub d x t) = vinst (render t) y d.
Proof.
  induction t; intros d x y H; cbn [render sub vinst].
  - unfold vinstVar. destruct (Nat.eqb i d) eqn:eq.
    + apply Nat.eqb_eq in eq. subst i. now rewrite Nat.ltb_irrefl.
    + apply Nat.eqb_neq in eq. destruct (Nat.ltb i d) eqn:a, (Nat.ltb d i) eqn:b;
        try reflexivity; apply Nat.ltb_lt in a || apply Nat.ltb_ge in a;
        apply Nat.ltb_lt in b || apply Nat.ltb_ge in b; lia.
  - rewrite (IHt (S d) _ y); [reflexivity|].
    now rewrite render_lift, H, vliftN_comp.
  - now rewrite (IHt1 _ _ _ H), (IHt2 _ _ _ H).
Qed.

Lemma render_beta b x : render (sub 0 x b) = vinst0 (render b) (render x).
Proof. apply render_sub. now rewrite vliftN_zero. Qed.

Theorem render_step E U pat t u :
  Arrows.step t u -> forall G, VParRedT E U pat G (render t) (render u).
Proof.
  induction 1; intro G; cbn [render].
  - rewrite render_beta. apply VPRT_beta; apply VParRedT_refl.
  - apply VPRT_lam; [apply VParRedT_refl|auto].
  - apply VPRT_app; [auto|apply VParRedT_refl].
  - apply VPRT_app; [apply VParRedT_refl|auto].
Qed.

Local Abbreviation steps := (VRTClosure (@Arrows.step unit)).

Lemma under_steps b c : steps b c -> steps (lam tt b) (lam tt c).
Proof.
  induction 1; [exact VRTC_rfl|]. exact (VRTC_tail IHVRTClosure (under tt _ _ H0)).
Qed.

Lemma app_steps f g x y :
  steps f g -> steps x y -> steps (app f x) (app g y).
Proof.
  intros p q. refine (@VRTC_trans _ _ _ (app g x) _ _ _).
  - clear q. induction p as [|j k _ ih h]; [exact VRTC_rfl|].
    exact (VRTC_tail ih (Arrows.left _ _ x h)).
  - induction q as [|j k _ ih h]; [exact VRTC_rfl|].
    exact (VRTC_tail ih (Arrows.right g _ _ h)).
Qed.

(** A parallel step can contract zero or many redexes. Sequentialize the
    subcomputations before contracting the root. The binder itself cannot
    reduce, because its annotation is the fixed normal form strat_bottom. *)
Lemma bottom_fixed E U G z :
  VParRedT E U vpat_empty G strat_bottom z -> z = strat_bottom.
Proof.
  intro H. inversion H; subst; try contradiction.
  match goal with
  | a : VParRedT _ _ _ _ (VSort _) _, b : VParRedT _ _ _ _ (VBVar _) _ |- _ =>
      inversion a; subst; try contradiction; inversion b; subst; try contradiction; reflexivity
  end.
Qed.

Lemma parallel_reflect E U G p q :
  VParRedT E U vpat_empty G p q ->
  forall t, p = render t -> exists u, steps t u /\ render u = q.
Proof.
  induction 1 as [G i | G u | G c us | G f g a b _ pf _ pa |
    G A A' b c ha _ _ pb | G A A' b c _ _ _ _ |
    G A b c x y _ pb _ px |]; try contradiction;
    intros [j|[] k|m n] h; cbn [render] in h; try discriminate; injection h as h; subst.
  - eexists. split; [exact VRTC_rfl|reflexivity].
  - destruct (pf _ eq_refl) as [g' [r <-]], (pa _ eq_refl) as [b' [s <-]].
    exists (app g' b'). split; [now apply app_steps|reflexivity].
  - destruct (pb _ eq_refl) as [c' [r <-]]. rewrite (bottom_fixed ha).
    exists (lam tt c'). split; [now apply under_steps|reflexivity].
  - destruct m as [i|[] b'|f a]; cbn [render] in *; try discriminate.
    match goal with e : VLam _ _ = VLam _ _ |- _ => injection e; intros; subst end.
    destruct (pb _ eq_refl) as [d [r <-]], (px _ eq_refl) as [z [s <-]].
    exists (sub 0 z d). split; [|apply render_beta].
    exact (VRTC_tail (app_steps (under_steps r) s) (beta tt d z)).
Qed.

Theorem parallel_image E U G t q :
  VParRedTS E U vpat_empty G (render t) q <->
  exists u, steps t u /\ render u = q.
Proof.
  split.
  - induction 1 as [|p z _ [v [r <-]] h].
    + exists t. split; [exact VRTC_rfl|reflexivity].
    + destruct (parallel_reflect h (t:=v) eq_refl) as [u [s eq]].
      exists u. split; [exact (VRTC_trans r s)|exact eq].
  - intros [u [r <-]]. induction r as [|v w _ ih h]; [exact VRTC_rfl|].
    exact (VRTC_tail ih (render_step E U vpat_empty h G)).
Qed.

Theorem parallel_exact E U G t u :
  steps t u <-> VParRedTS E U vpat_empty G (render t) (render u).
Proof.
  rewrite parallel_image. split; [now exists u|].
  intros [v [r h]]. now rewrite <- (render_inj h).
Qed.

Definition identity := lam tt (var 0).
Definition dup := lam tt (app (var 0) (var 0)).
Definition omega := app dup dup.

Theorem identity_normal E U G : VWHNF E U vpat_empty G (render identity).
Proof. apply VWHNF_lam. Qed.

Theorem omega_loop E U G :
  VWHRed E U vpat_empty G (render omega) (render omega).
Proof. exact (@VWHR_beta E U vpat_empty G strat_bottom
  (VApp (VBVar 0) (VBVar 0)) (render dup)). Qed.

Theorem omega_diverges E U G y :
  VWHRedS E U vpat_empty G (render omega) y -> ~ VWHNF E U vpat_empty G y.
Proof.
  intro path. assert (eq : y = render omega).
  { induction path as [|p z _ ih h]; [reflexivity|]. subst p.
    exact (VWHRed_vpat_empty_determ h (omega_loop E U G)). }
  subst y. exact (fun wh => wh _ (omega_loop E U G)).
Qed.

Print Assumptions render_inj.
Print Assumptions render_lift.
Print Assumptions render_sub.
Print Assumptions render_beta.
Print Assumptions render_step.
Print Assumptions under_steps.
Print Assumptions app_steps.
Print Assumptions bottom_fixed.
Print Assumptions parallel_reflect.
Print Assumptions parallel_image.
Print Assumptions parallel_exact.
Print Assumptions identity_normal.
Print Assumptions omega_loop.
Print Assumptions omega_diverges.
