(** Subject reduction in a theory admitting all programs. No selector
    equality, irrelevance of data or product cancellation is assumed. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Reduction Universal GenericProgram EliminationWitness
  Escape StratChain StratGeneric Unbounded CollapseTest.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma universal_wrap E U G x A P :
  VEnvWF E -> universal_programs E -> VCtxWF E U G ->
  VHasType E U G x A -> VHasType E U G P (VSort VLZero) ->
  VHasType E U G (wrap x) P.
Proof.
  intros wf all wg tx tp.
  destruct (VIsDefEq_isType wf wg tx) as [u ta].
  pose proof (strat_prop_product (VIsDefEq_sort_r wf wg ta) ta
    (VIsDefEq_weak A (VEnvWF_closed wf) tp)) as arrow.
  pose proof (VHasType_app (all U G identity _ wg (le_n 1) arrow) tx) as out.
  now rewrite vinst0_vlift in out.
Qed.

Theorem program_probe E : VEnvWF E -> universal_programs E ->
  VHasType E 1 [] (wrap generic) strat_bottom.
Proof.
  intros wf all. exact (@universal_wrap E 1 [] _ _ _ wf all I
    (VHasType_sort E 1 [] (VLParam 0) (Nat.lt_0_succ 0)) (strat_bottom_typed E 1 [])).
Qed.

Theorem program_preservation E :
  VEnvWF E -> universal_programs E ->
  (ProbePreserves E <-> collapsed E) /\
  (HeadPreserves E <-> collapsed E) /\
  (ParallelSound E <-> collapsed E).
Proof.
  intros wf all.
  assert (force : ProbePreserves E -> collapsed E)
    by (intro p; exact (proj1 (bottom_sort_test wf) (p (program_probe wf all)))).
  split.
  - split; [exact force|intro c; exact (head_probe (parallel_head (collapse_parallel c)))].
  - split.
    + split; [intro h; exact (force (head_probe h))|intro c; exact (parallel_head (collapse_parallel c))].
    + split; [intro h; exact (force (head_probe (parallel_head h)))|exact (@collapse_parallel E)].
Qed.

Corollary program_counterexample E :
  VEnvWF E -> universal_programs E -> ~ collapsed E ->
  VHasType E 1 [] (wrap generic) strat_bottom /\
  VWHRed E 1 vpat_empty [] (wrap generic) generic /\
  ~ VHasType E 1 [] generic strat_bottom.
Proof.
  intros wf all nc. split; [exact (program_probe wf all)|].
  split; [apply unwrap|intro h; exact (nc (proj1 (bottom_sort_test wf) h))].
Qed.

Print Assumptions universal_wrap.
Print Assumptions program_probe.
Print Assumptions program_preservation.
Print Assumptions program_counterexample.
