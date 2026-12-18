(** Exact tests for complete collapse in ANY well-formed global environment.
    One term-closed typing of a single sort at Prop suffices. Equivalently,
    ask whether the two Church selectors coincide at any unbounded rank. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping EnvDeclTheory PatternConfluence.
From Joint Require Import Elimination EliminationExact ErasedRank GenericRank
  Unbounded TraceCollapse CollapseExact PullTrace ProofBranches.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem sort_test E : VEnvWF E ->
  (VHasType E 1 [] (VSort (VLParam 0)) (VSort VLZero) <-> collapsed E).
Proof.
  intro wf. split.
  - intro h. apply (proj1 (flatten_exact wf)).
    pose proof (@VHasType_instL E 1 1 [VLSucc (VLSucc (VLParam 0))] [] _ _
      ltac:(constructor;[exact (Nat.lt_0_succ 0)|constructor]) h) as low.
    destruct (flatten_wf E) as [a [b _]].
    exact (VDF_proofIrrel low a b).
  - intro c. apply (proj2 (c 1 [] _ _ _ I)). cbn. repeat split; lia.
Qed.

Theorem selector_test {E U v} :
  VEnvWF E -> vlevel_wf U v -> unbounded v ->
  (VIsDefEqU E U [] (projection v 1) (projection v 0) <-> collapsed E).
Proof.
  intros wf w un. rewrite (projections_untyped_iff wf w).
  split; [exact (unbounded_erases_all wf w un)|].
  intros c W us len ok.
  exact (proj1 (collapse_iff_erasure wf) c W _ (vlevel_inst_wf_any v ok)).
Qed.

Theorem dependent_test {E U v} :
  Elim.Base E -> VEnvWF E -> vlevel_wf U v -> unbounded v ->
  (VIsDefEqU E U [] (Elim.bind v (VBVar 1)) (Elim.bind v (VBVar 0)) <-> collapsed E).
Proof.
  intros base wf w un. rewrite (dependent_closed_iff base wf w).
  rewrite <- (projections_untyped_iff wf w). exact (selector_test wf w un).
Qed.

(** The ordinary three-lambda true and false terms at one free level. *)
Theorem church_test E : VEnvWF E ->
  (VIsDefEqU E 1 [] (projection (VLParam 0) 1) (projection (VLParam 0) 0) <->
    VHasType E 1 [] (VSort (VLParam 0)) (VSort VLZero)).
Proof.
  intro wf. rewrite (sort_test wf).
  apply selector_test; [exact wf|exact (Nat.lt_0_succ 0)|].
  intro n. exists [n]. apply Nat.le_refl.
Qed.

(** The phenomenon is permanent under well-formed extensions. *)
Theorem collapse_monotone E F :
  VEnvWF E -> VEnvWF F -> venv_ordered E F -> collapsed E -> collapsed F.
Proof.
  intros we wf le c. apply (proj1 (sort_test wf)).
  exact (VEnvOrdered_preserve_VIsDefEq le (proj2 (sort_test we) c)).
Qed.

Print Assumptions sort_test.
Print Assumptions selector_test.
Print Assumptions dependent_test.
Print Assumptions church_test.
Print Assumptions collapse_monotone.
