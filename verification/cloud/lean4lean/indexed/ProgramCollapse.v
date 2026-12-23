(** Universal programming need not collapse the hierarchy. In its
    presence a single closed demand on product cancellation is equivalent
    to full collapse. The outer probe homogenizes conversion universes. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StrengthClosed StratGeneric Universal GenericProgram
  Unbounded Escape ProgramEscape Transitions.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma path_probe E U G P Q : VEnvWF E -> VCtxWF E U G ->
  cast_path E U G P Q ->
  VIsDefEq E U G (strat_probe P) (strat_probe Q) (VSort VLZero).
Proof.
  intros wf wg path. induction path.
  - exact (strat_probe_map wf wg (ex_intro _ _ H)).
  - exact (VDF_trans IHpath1 IHpath2).
Qed.

Definition upper := VSort (VLSucc (VLParam 0)).
Definition double A := strat_probe (strat_probe A).
Definition cancel_two E :=
  VIsDefEq E 1 [] (double upper) (double strat_bottom) (VSort VLZero) ->
  SortedEq E 1 [] upper strat_bottom.

Lemma pi_twice E : SortedPiCancellation E -> cancel_two E.
Proof.
  intros pi e.
  pose proof (proj1 (@pi 1 [] _ _ _ _ I (ex_intro _ _ e))) as inner.
  exact (proj1 (@pi 1 [] _ _ _ _ I inner)).
Qed.

Theorem double_equality E : VEnvWF E -> universal_programs E ->
  VIsDefEq E 1 [] (double upper) (double strat_bottom) (VSort VLZero).
Proof.
  intros wf all. pose proof (proj1 (universal_iff_paths wf) all) as paths.
  pose proof (@strat_prop_product E 1 [] _ _ _ (VLSucc (VLSucc (VLParam 0)))
    (Nat.lt_0_succ 0) (VHasType_sort E 1 [] (VLSucc (VLParam 0)) (Nat.lt_0_succ 0))
    (strat_bottom_typed E 1 _)) as a.
  pose proof (@strat_prop_product E 1 [] _ _ _ VLZero I (strat_bottom_typed E 1 [])
    (strat_bottom_typed E 1 _)) as b.
  exact (@path_probe E 1 [] _ _ wf I (paths 1 [] _ _ I a b)).
Qed.

Theorem program_cancellation E : VEnvWF E -> universal_programs E ->
  (cancel_two E <-> collapsed E) /\
  (SortedPiCancellation E <-> collapsed E).
Proof.
  intros wf all.
  assert (force : cancel_two E -> collapsed E).
  { intro cancel. destruct (cancel (double_equality wf all)) as [u eq].
    apply (proj1 (bottom_sort_test wf)).
    exact (VDF_defeqDF eq (VHasType_sort E 1 [] (VLParam 0) (Nat.lt_0_succ 0))). }
  split.
  - split; [exact force|intro c; exact (pi_twice (collapse_pi c))].
  - split; [intro pi; exact (force (pi_twice pi))|apply collapse_pi].
Qed.

Theorem cancellation_preservation E : VEnvWF E -> universal_programs E ->
  (SortedPiCancellation E <-> ParallelSound E) /\
  (SortedPiCancellation E <-> HeadPreserves E).
Proof.
  intros wf all.
  destruct (program_preservation wf all) as [_ [head beta]].
  rewrite (proj2 (program_cancellation wf all)), head, beta. tauto.
Qed.

Print Assumptions path_probe.
Print Assumptions pi_twice.
Print Assumptions double_equality.
Print Assumptions program_cancellation.
Print Assumptions cancellation_preservation.
