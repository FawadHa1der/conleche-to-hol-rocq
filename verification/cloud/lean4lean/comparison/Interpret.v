(* SPDX-License-Identifier: Apache-2.0 *)
(** Simultaneous interpretation of constants by closed terms. Unlike a
    translation by fresh variables, this leaves the context length intact.
    The constant and substitution cases generalize the single-definition
    argument of LeanPort.InjectivityPreservation.ad_forward. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Elimination GenericRank Spectrum SelectorTheory WeakHead.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint interpret (un : name -> VExpr) (e : VExpr) : VExpr :=
  match e with
  | VBVar i => VBVar i
  | VSort v => VSort v
  | VConst c ls => vinstL ls (un c)
  | VApp a b => VApp (interpret un a) (interpret un b)
  | VLam a b => VLam (interpret un a) (interpret un b)
  | VForallE a b => VForallE (interpret un a) (interpret un b)
  end.

Definition realizes (E F : VEnv) (un : name -> VExpr) :=
  forall c ci, venv_constants E c = Some ci ->
    VHasType F (vc_uvars ci) [] (un c) (interpret un (vc_type ci)).

Definition realizes_rules (E F : VEnv) (un : name -> VExpr) :=
  forall df, venv_defeqs E df ->
    VIsDefEq F (vdf_uvars df) [] (interpret un (vdf_lhs df))
      (interpret un (vdf_rhs df)) (interpret un (vdf_type df)).

Lemma interpret_free un e : constant_free e -> interpret un e = e.
Proof.
  induction e; cbn; try reflexivity; try contradiction;
    intros [a b]; now rewrite (IHe1 a), (IHe2 b).
Qed.

Lemma interpret_ctx_free un G :
  Forall constant_free G -> map (interpret un) G = G.
Proof. induction 1; [reflexivity|]. cbn. now rewrite (interpret_free un H), IHForall. Qed.

Lemma interpret_instL un e ls :
  interpret un (vinstL ls e) = vinstL ls (interpret un e).
Proof.
  induction e; cbn; try reflexivity; [now rewrite vinstL_vinstL|..];
    now rewrite IHe1, IHe2.
Qed.

Section Closed.
Context {un : name -> VExpr} (closed : forall c, vclosed (un c)).

Lemma interpret_liftN e n : forall k,
  vliftN n k (interpret un e) = interpret un (vliftN n k e).
Proof.
  induction e; intro k; cbn; try reflexivity.
  - apply vclosedN_vliftN_eq. apply vclosedN_mono with (k1:=0).
    + apply Nat.le_0_l.
    + apply vinstL_preserves_vclosedN. apply closed.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2.
Qed.

Lemma interpret_inst e x : forall k,
  vinst (interpret un e) (interpret un x) k = interpret un (vinst e x k).
Proof.
  induction e; intro k; cbn; try reflexivity.
  - unfold vinstVar. destruct (Nat.ltb n k), (Nat.eqb n k);
      try reflexivity; apply interpret_liftN.
  - apply vclosedN_vinst_eq. apply vclosedN_mono with (k1:=0).
    + apply Nat.le_0_l.
    + apply vinstL_preserves_vclosedN. apply closed.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2.
Qed.

Theorem interpret_judgment E F :
  VEnvWF F -> realizes E F un -> realizes_rules E F un ->
  forall U G x y T, VIsDefEq E U G x y T ->
    VIsDefEq F U (map (interpret un) G) (interpret un x) (interpret un y) (interpret un T).
Proof.
  intros wf known rules U G x y T eq. induction eq; cbn [interpret map].
  - apply VDF_bvar. apply VLookup_map_f; [intro e; apply interpret_liftN|exact H].
  - now apply VDF_symm.
  - eapply VDF_trans; eassumption.
  - now apply VDF_sortDF.
  - rewrite interpret_instL. apply (VIsDefEq_weak0 _ (VEnvWF_closed wf)).
    eapply VIsDefEq_eqUpToLevels; [exact wf|exact I| |].
    + exact (VIsDefEq_instL H0 (known _ _ H)).
    + apply VEqUpToLevels_vinstL_any; assumption.
  - unfold vinst0. rewrite <- interpret_inst. eapply VDF_appDF; eassumption.
  - eapply VDF_lamDF; eassumption.
  - eapply VDF_forallEDF; eassumption.
  - eapply VDF_defeqDF; eassumption.
  - unfold vinst0. rewrite <- !interpret_inst. eapply VDF_beta; eassumption.
  - unfold vlift. rewrite <- interpret_liftN. now apply VDF_eta.
  - eapply VDF_proofIrrel; eassumption.
  - rewrite !interpret_instL. apply (VIsDefEq_weak0 _ (VEnvWF_closed wf)).
    exact (VIsDefEq_instL H0 (rules _ H)).
Qed.
End Closed.

(** The auxiliary theory has the same judgments as the recursor theory
    and only one extra equation. The equation itself has no constants. *)
Theorem interpret_elim E F U v un :
  vlevel_wf U v -> venv_add_induct venv_empty (Elim.decl U v) = Some E ->
  VEnvWF F -> equal_selectors F U v ->
  (forall c, vclosed (un c)) -> realizes E F un ->
  forall W G x y T, VIsDefEq E W G x y T ->
    VIsDefEq F W (map (interpret un) G) (interpret un x) (interpret un y) (interpret un T).
Proof.
  intros w add wf sel cl sig W G x y T eq.
  pose proof (proj1 (proj2 (replace_exact w add)) W G x y T eq) as aux.
  refine (@interpret_judgment un cl (replace_rules E U v) F wf sig _ W G x y T aux).
  intros df [->|[]].
  exact (proj2 (projections_iff wf w) (proj1 (projections_untyped_iff wf w) sel)).
Qed.

Print Assumptions interpret_free.
Print Assumptions interpret_ctx_free.
Print Assumptions interpret_instL.
Print Assumptions interpret_liftN.
Print Assumptions interpret_inst.
Print Assumptions interpret_judgment.
Print Assumptions interpret_elim.
