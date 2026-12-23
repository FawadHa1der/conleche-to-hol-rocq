(** A complete test for simulating the two-branch recursor.
    This theorem works for all scoped motives, bounded or unbounded.
    The comparison is between declarative theories, with no restriction
    on judgments mentioning the new constants. *)
From Stdlib Require Import List Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import ProofBranches Elimination ErasedRank GenericRank
  Spectrum TransferRule PureMoreTransport PullTrace.
Import ListNotations Branches Elim.
Set Implicit Arguments.
Unset Strict Implicit.

Definition signatures_in (E F : VEnv) :=
  forall n ci, venv_constants E n = Some ci -> venv_constants F n = Some ci.

(** Among theories with these signatures, one equation is necessary and
    sufficient for inclusion of every judgment, even in open contexts. *)
Theorem inclusion_test E F U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  VEnvWF F -> signatures_in E F ->
  (IncludedTheory E F <-> equal_selectors F U v).
Proof.
  intros w add wf sig. split.
  - intro sub. exists (projection_type v). apply sub. exact (proj2 (projections_iff
      (VEnvDeclsWF_to_VEnvWF (step w add)) w) (recursor_erases w add)).
  - intro sel. destruct (signature add) as [h f].
    assert (hf : Base F).
    { constructor; apply sig; [exact (knowsB h)|exact (knowsL h)|exact (knowsR h)]. }
    pose proof (proj2 (erased_rank_iff wf w)
      (proj1 (projections_untyped_iff wf w) sel)) as erase.
    pose proof (iotas_by_erasure wf hf w (sig nameF _ f) erase) as derive.
    apply theory_inclusion; [exact wf|exact sig|].
    cbn in add. inversion add; subst E.
    intros d [->|[->|[]]]; apply derive; cbn; auto.
Qed.

Definition selector_at U v := Build_VDefEq U (projection v 1)
  (projection v 0) (projection_type v).

Lemma selector_at_wf E U v : vlevel_wf U v -> VDefEqWF E (selector_at U v).
Proof.
  intro w. pose proof (VHasType_sort E U [] v w) as ty.
  pose proof (@VHasType_bvar E U [VSort v] 0 _ (VLookupZero (VSort v) [])) as a.
  pose proof (@VHasType_bvar E U [VBVar 0; VSort v] 1 _
    (VLookupSucc (VBVar 0) (VLookupZero (VSort v) []))) as b.
  pose proof (@VHasType_bvar E U (generic_context v) 1 _
    (VLookupSucc (VBVar 1) (VLookupZero (VBVar 0) [VSort v]))) as x.
  pose proof (@VHasType_bvar E U (generic_context v) 0 _
    (VLookupZero (VBVar 1) [VBVar 0; VSort v])) as y.
  split; [exact (VHasType_lam ty (VHasType_lam a (VHasType_lam b x)))|].
  split; [exact (VHasType_lam ty (VHasType_lam a (VHasType_lam b y)))|].
  cbn. repeat split; lia.
Qed.

Definition stripped (E:VEnv) := Build_VEnv (venv_constants E) (fun _ => False).
Definition replace_rules E U v := venv_add_defeq (stripped E) (selector_at U v).

Lemma signatures_wf E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  VEnvWF (stripped E).
Proof.
  intros w add. pose proof (declaration_wf w) as typed.
  unfold venv_add_induct in add.
  destruct (venv_add_const_vals venv_empty (ind_type_consts (decl U v))) as [M|] eqn:a; [|discriminate].
  destruct (venv_add_const_vals M (ind_ctor_consts (decl U v))) as [N|] eqn:b; [|discriminate].
  destruct (venv_add_const_vals N (vid_recs (decl U v))) as [P|] eqn:c; [|discriminate].
  pose proof (proj1 (venv_add_const_vals_wf VEnvWF_empty (vid_wf_types typed) a)) as wm.
  pose proof (proj1 (venv_add_const_vals_wf wm (vid_wf_ctors typed a) b)) as wn.
  pose proof (proj1 (venv_add_const_vals_wf wn (vid_wf_recs typed a b) c)) as wp.
  inversion add; subst E. cbn in a. inversion a; subst M.
  cbn in b. inversion b; subst N. cbn in c. inversion c; subst P. exact wp.
Qed.

Theorem replace_exact E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  VEnvWF (replace_rules E U v) /\ SameTheory E (replace_rules E U v).
Proof.
  intros w add. pose proof (VEnvDeclsWF_to_VEnvWF (step w add)) as wf.
  pose proof (VEnvWF_add_defeq (signatures_wf w add) (selector_at_wf _ w)) as wf'.
  split; [exact wf'|]. split.
  - apply (proj2 (inclusion_test w add wf' (fun n ci h => h))).
    exists (projection_type v).
    exact (@VIsDefEq_extra0 _ (selector_at U v) wf' (or_introl eq_refl)).
  - apply theory_inclusion; [exact wf|exact (fun n ci h => h)|].
    intros d [->|[]]. exact (proj2 (projections_iff wf w) (recursor_erases w add)).
Qed.

Print Assumptions inclusion_test.
Print Assumptions selector_at_wf.
Print Assumptions signatures_wf.
Print Assumptions replace_exact.
