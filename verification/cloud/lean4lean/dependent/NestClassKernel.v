(** Joint diagonal for both typing relations.

    After replacing the lists of claims by arbitrary heights of the
    proposition tower, the two kernels make *identical* distinctions.
    Their raw equalities have different contracts. ConLeche's untyped
    DefEq accepts the equation to a fixed proof at every pair of
    heights. Its Infer derives a type precisely on the diagonal. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From ConLeche Require Import Syntax Kernel.
From Joint Require Import StratChain NestKernel Injectivity SepBridge
  NestClassGuard NestClassBatch NestClassContext NestClassBlind NestClassDiagonal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation wg := (I : VCtxWF E 0 []).

Definition gate n m := guard (stairs n) (stairs m) strat_bottom.
Definition query n m := identity_at (gate n m).

Theorem query_lean n m : VExprWF E 0 [] (query n m) <-> n = m.
Proof.
  split.
  - intros [T h]. destruct (@VHasType_lam_inv E 0 [] _ _ _ VEnvWF_empty wg h)
      as [[u ht] _].
    destruct (@guard_inv E 0 [] _ _ _ _ VEnvWF_empty empty_injectivity wg ht)
      as [[v eq] _]. exact (proj1 (stairs_exact n m) (ex_intro _ _ eq)).
  - intros <-. pose proof (guard_beta VEnvWF_empty (ex_intro _ VLZero (stairs_prop n))
      (strat_bottom_typed E 0 [])) as d.
    eexists. exact (identity_at_typed (VIsDefEq_refl_l d)).
Qed.

Theorem query_semantics n m : ContextEqual (toCon (query n m)) (toCon fixed_proof).
Proof.
  intros V ST cval D phi t u pl.
  pose proof (guard_beta VEnvWF_empty (ex_intro _ VLZero (stairs_prop m))
    (strat_bottom_typed E 0 [])) as d.
  pose proof (VDF_lamDF d (@VHasType_bvar E 0 _ 0 _ (VLookupZero (gate m m) []))) as h.
  refine (same_plug _ pl).
  refine (same_trans (q := toCon (query m m)) _
    (@closed_agreement V ST cval D phi _ _ _ _ h)).
  apply (same_plug (@identity_same V ST cval D phi _ _ _ (stairs_prop n) (stairs_prop m))).
  apply plug_lam; [apply plug_app; [apply plug_keep|apply plug_hole]|apply plug_keep].
Qed.

Definition tower n := toCon (stairs n).

Lemma stairs_lift n : vlift (stairs n) = stairs n.
Proof.
  apply vclosedN_vliftN_eq.
  exact (proj1 (VIsDefEq_closedN (VEnvWF_closed VEnvWF_empty) (stairs_prop n) I)).
Qed.

Lemma tower_step n : tower (S n) = EForall (tower n) (tower n).
Proof. unfold tower. cbn [stairs]. unfold repeat_type. now rewrite stairs_lift. Qed.

Lemma tower_lift n k : liftN 1 k (tower n) = tower n.
Proof.
  revert k. induction n as [|n ih]; intro k; [reflexivity|].
  rewrite tower_step. cbn [liftN]. now rewrite !ih.
Qed.

Lemma tower_safe n G : Safe G (tower n).
Proof.
  revert G. induction n as [|n ih]; intro G.
  - split; [exact I|]. now exists LZero.
  - rewrite tower_step. split; apply ih.
Qed.

Lemma sync_tower n m : Sync (tower n) (tower m) -> n = m.
Proof.
  revert m. induction n as [|n ih]; intros [|m] h; [reflexivity| | |].
  - rewrite tower_step in h. destruct m; exact (False_ind _ (proj1 h)).
  - rewrite tower_step in h. destruct n; exact (False_ind _ (proj1 h)).
  - rewrite !tower_step in h. f_equal. exact (ih m (proj1 h)).
Qed.

Definition arg n := ELam (tower n) (EBVar 0).
Definition fn m := ELam (tower (S m)) (tower 0).

Lemma gate_shape n m : toCon (gate n m) = EApp (fn m) (arg n).
Proof. reflexivity. Qed.

Lemma red_pi D G t b r : Red D G (EForall t b) r -> r = EForall t b.
Proof.
  intro step. remember (EForall t b) as e eqn:eq.
  induction step; try discriminate.
  - reflexivity.
  - specialize (IHstep1 eq). subst. now apply IHstep2.
Qed.

Lemma infer_arg D G n t : Infer D G (arg n) t -> t = tower (S n).
Proof.
  unfold arg. intro h. inversion h; subst.
  match goal with h : Infer _ _ (EBVar _) _ |- _ => inversion h; subst end.
  match goal with h : nth_error _ 0 = _ |- _ =>
    cbn [nth_error] in h; injection h; intro; subst end.
  now rewrite tower_lift, tower_step.
Qed.

Lemma infer_gate D G n m t : Infer D G (toCon (gate n m)) t -> n = m.
Proof.
  rewrite gate_shape. unfold fn. intro h. inversion h; subst.
  match goal with h : Infer _ _ (ELam _ _) _ |- _ => inversion h; subst end.
  match goal with h : Red _ _ (EForall _ _) _ |- _ =>
    pose proof (red_pi h) as eq; injection eq; intros; subst end.
  match goal with h : Infer _ _ (arg _) _ |- _ =>
    pose proof (infer_arg h); subst end.
  match goal with h : DefEq _ _ _ _ |- _ =>
    exact (Nat.succ_inj _ _ (sync_tower (kernel_sync _ _ _ _ h
      (tower_safe (S n) G) (tower_safe (S m) G)))) end.
Qed.

Lemma gate_diag D G n : exists u, Infer D G (toCon (gate n n)) (ESort u).
Proof.
  rewrite gate_shape.
  destruct (safe_infer D _ _ (tower_safe n G)) as [u hn].
  destruct (safe_infer D _ _ (tower_safe (S n) G)) as [v hs].
  destruct (safe_infer D _ _ (tower_safe 0 (tower (S n) :: G))) as [w hb].
  exists w. unfold fn, arg.
  apply (@Infer_app D G _ _ (EForall (tower (S n)) (ESort w))
    (tower (S n)) (ESort w) (EForall (tower n) (liftN 1 0 (tower n)))).
  - eapply Infer_lam; [exact hs|apply Red_refl|exact hb].
  - apply Red_refl.
  - eapply Infer_lam; [exact hn|apply Red_refl|].
    exact (@Infer_bvar D (tower n :: G) 0 (tower n) eq_refl).
  - rewrite tower_lift, tower_step. apply DefEq_refl.
Qed.

Theorem query_kernel D n m : (exists T, Infer D [] (toCon (query n m)) T) <-> n = m.
Proof.
  split.
  - intros [T h]. inversion h; subst.
    eapply infer_gate. eassumption.
  - intros <-. destruct (gate_diag D [] n) as [u h].
    eexists. eapply Infer_lam; [exact h|apply Red_refl|].
    exact (@Infer_bvar D [toCon (gate n n)] 0 (toCon (gate n n)) eq_refl).
Qed.

Theorem query_joint D n m :
  (exists T, Infer D [] (toCon (query n m)) T) <-> VExprWF E 0 [] (query n m).
Proof. now rewrite query_lean, query_kernel. Qed.

Theorem query_defeq D n m :
  DefEq D [] (toCon (query n m)) (toCon fixed_proof).
Proof.
  eapply DefEq_lam with (t1 := tower 0) (t2 := tower 0).
  - eapply DefEq_redL; [apply Red_beta|apply DefEq_refl].
  - apply DefEq_refl.
  - exact (@Infer_bvar D [tower 0] 0 (tower 0) eq_refl).
  - exact (@Infer_bvar D [tower 0] 0 (tower 0) eq_refl).
  - apply DefEq_refl.
Qed.

Print Assumptions query_lean.
Print Assumptions query_semantics.
Print Assumptions query_kernel.
Print Assumptions query_joint.
Print Assumptions query_defeq.
