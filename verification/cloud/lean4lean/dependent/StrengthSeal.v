(** Assembly language of independent type-formation obligations. The
    output is always closed in term variables and contains no globals.
    Separate obligations can safely reuse the same universe parameters.
    A scope check prevents a parameter out of range in one obligation
    from being accidentally bound by the larger ambient universe count. *)
From Stdlib Require Import Bool.
From Joint Require Export StratScope StrengthCast StratChain.
From Joint Require Import Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation wf := VEnvWF_empty.

Definition Form U A := VIsType E U [] A.
Definition clash := VApp (VSort VLZero) (VSort VLZero).

Lemma clash_invalid U : ~ Form U clash.
Proof.
  intros [u ty].
  destruct (@VHasType_app_inv E U [] _ _ _ wf I ty) as [A [B [tf _]]].
  exact (defeq_sort_forallE_inv empty_injectivity (I : VCtxWF E U [])
    (VIsDefEq_uniqU wf empty_injectivity (I : VCtxWF E U [])
      (VHasType_sort E U [] VLZero I) tf)).
Qed.

Fixpoint noGlobals (t : VExpr) : bool :=
  match t with
  | VBVar _ | VSort _ => true
  | VConst _ _ => false
  | VApp f a | VLam f a | VForallE f a => noGlobals f && noGlobals a
  end.

Lemma noGlobals_iff t : noGlobals t = true <-> forall c, vexpr_no_const c t.
Proof.
  induction t as [i|u|m ls|f ih a ia|f ih a ia|f ih a ia];
    cbn [noGlobals vexpr_no_const]; try solve [split; auto].
  - split; [discriminate|]. intro h. contradiction (h m eq_refl).
  - rewrite andb_true_iff, ih, ia. firstorder.
  - rewrite andb_true_iff, ih, ia. firstorder.
  - rewrite andb_true_iff, ih, ia. firstorder.
Qed.

Definition Clean U t :=
  vclosed t /\ vlevelWF U t /\ forall c, vexpr_no_const c t.
Definition cleanCheck U t := scopedTerm U 0 t && noGlobals t.
Lemma cleanCheck_spec U t : cleanCheck U t = true <-> Clean U t.
Proof.
  unfold Clean, cleanCheck, vclosed. rewrite andb_true_iff, scopedTerm_iff, noGlobals_iff.
  tauto.
Qed.

Lemma typed_clean {U t} : VExprWF E U [] t -> Clean U t.
Proof.
  intros [T h].
  split; [exact (proj1 (VIsDefEq_closedN (VEnvWF_closed wf) h I))|].
  split; [exact (proj1 (VIsDefEq_levelWF h I))|].
  intro c. assert (absent : venv_constants E c = None) by reflexivity.
  destruct (VEnvWF_no_const wf absent) as [cs ds].
  exact (proj1 (VIsDefEq_no_const absent cs ds (Forall_nil _) h)).
Qed.

Definition sanitize U t := if cleanCheck U t then t else clash.

Lemma sanitize_clean U t : Clean U (sanitize U t).
Proof.
  unfold sanitize. destruct (cleanCheck U t) eqn:h.
  - exact (proj1 (cleanCheck_spec U t) h).
  - apply cleanCheck_spec. reflexivity.
Qed.

Lemma form_transport {U M t} :
  vlevelWF M t -> Form U t -> Form M t.
Proof.
  intros levels [u h].
  pose proof (VHasType_instL (vlevel_params_wf M) h) as moved.
  rewrite (vinstL_params levels) in moved.
  exists (vlevel_inst (vlevel_params M) u). exact moved.
Qed.

Lemma form_extend {U M t} :
  U <= M -> Form U t -> Form M t.
Proof.
  intros le [u h].
  pose proof (proj1 (VIsDefEq_levelWF h I)) as levels.
  assert (ok : Forall (vlevel_wf M) (vlevel_params U)).
  { eapply Forall_impl; [|apply vlevel_params_wf].
    intros v. exact (@vlevel_wf_mono U M v le). }
  pose proof (VHasType_instL ok h) as moved.
  rewrite (vinstL_params levels) in moved.
  exists (vlevel_inst (vlevel_params U) u). exact moved.
Qed.

Theorem sanitize_exact U M t :
  U <= M -> (Form M (sanitize U t) <-> Form U t).
Proof.
  intro le. unfold sanitize. destruct (cleanCheck U t) eqn:h.
  - split; [|exact (form_extend le)].
    apply form_transport. exact (proj1 (proj2 (proj1 (cleanCheck_spec U t) h))).
  - split.
    + intro bad. contradiction (clash_invalid bad).
    + intros [u ht]. pose proof (typed_clean (ex_intro _ _ ht)) as ok.
      discriminate (eq_trans (eq_sym h) (proj2 (cleanCheck_spec U t) ok)).
Qed.

Definition together A B := VForallE A (vlift B).
Lemma together_exact U A B :
  Form U (together A B) <-> Form U A /\ Form U B.
Proof.
  split.
  - intros [u h]. destruct (VHasType_forallE_inv wf h) as [ta [v tb]].
    split; [exact ta|]. exists v.
    exact (proj1 (@VHasType_weakN_iff E U 1 0 [] [A] B (VSort v) wf
      empty_injectivity (conj I ta) (VCtxLiftN_one A [])) tb).
  - intros [[u ta] [v tb]]. exists (VLIMax u v).
    exact (VHasType_forallE ta (VIsDefEq_weak A (VEnvWF_closed wf) tb)).
Qed.

(** Success is hidden in formation of an argument type. The body
    reduces to the same literal proposition for every successful input.
    This construction never asks for a proof of that proposition. *)
Definition sealTerm A :=
  VApp (VLam (VForallE A (vlift A)) strat_bottom) (test_type A).

Lemma seal_sound U A :
  VExprWF E U [] (sealTerm A) -> Form U A.
Proof.
  intros [T h]. destruct (@VHasType_app_inv E U [] _ _ _ wf I h)
    as [P [Q [_ hi]]]. exact (proj1 (@VHasType_lam_inv E U [] _ _ _ wf I hi)).
Qed.

Lemma seal_complete U A :
  Form U A -> VIsDefEq E U [] (sealTerm A) strat_bottom (VSort VLZero).
Proof.
  intros [u ha]. pose proof (VHasType_lam ha (VDF_bvar (VLookupZero A []))) as ti.
  exact (VDF_beta (strat_bottom_typed E U [VForallE A (vlift A)]) ti).
Qed.

Definition closeObligation U A := sanitize U (sealTerm A).

Lemma close_clean U A : Clean U (closeObligation U A).
Proof. exact (sanitize_clean U _). Qed.

Lemma close_sound U A : VExprWF E U [] (closeObligation U A) -> Form U A.
Proof.
  unfold closeObligation, sanitize. destruct (cleanCheck U (sealTerm A)).
  - exact (@seal_sound U A).
  - intros [T h]. destruct (@VHasType_app_inv E U [] _ _ _ wf I h) as [P [Q [tf _]]].
    contradiction (defeq_sort_forallE_inv empty_injectivity (I : VCtxWF E U [])
      (VIsDefEq_uniqU wf empty_injectivity (I : VCtxWF E U [])
        (VHasType_sort E U [] VLZero I) tf)).
Qed.

Lemma close_complete U A :
  Form U A -> VIsDefEq E U [] (closeObligation U A) strat_bottom (VSort VLZero).
Proof.
  intro ta. pose proof (seal_complete ta) as h.
  unfold closeObligation, sanitize.
  rewrite (proj2 (cleanCheck_spec U _) (typed_clean (ex_intro _ _ (VIsDefEq_refl_l h)))).
  exact h.
Qed.

Print Assumptions sanitize_clean.
Print Assumptions sanitize_exact.
Print Assumptions together_exact.
Print Assumptions close_clean.
Print Assumptions close_sound.
Print Assumptions close_complete.
