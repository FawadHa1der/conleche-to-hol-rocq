(** For the entire two-branch family one generic raw redex tests
    preservation. Soundness holds at both extremes for different reasons. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain Elimination ErasedRank Spectrum
  Unbounded CollapseTest Universal Separation SafeBeta Escape SelectorTheory.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma one_probe E : VEnvWF E -> at_number E 1 ->
  (ParallelSound E <-> collapsed E) /\ (HeadPreserves E <-> collapsed E).
Proof.
  intros wf one. pose proof (proj1 (probe_collapse wf one)) as test.
  split; split.
  - intro p. exact (test (head_probe (parallel_head p))).
  - apply collapse_parallel.
  - intro p. exact (test (head_probe p)).
  - intro c. exact (parallel_head (collapse_parallel c)).
Qed.

Section Family.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (Elim.decl U v) = Some E).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).

Theorem probe_exact :
  ProbePreserves E <-> DefEqInjectivity E \/ collapsed E.
Proof.
  split.
  - intro probe. destruct (safe_target U v) eqn:s.
    + left. exact (proj1 (safe_target_exact w add) s).
    + right. exact (proj1 (probe_collapse wf (unsafe_one w add s)) probe).
  - intros [inj|c]; apply head_probe, parallel_head.
    + exact (@safe_beta E wf inj).
    + exact (collapse_parallel c).
Qed.

Theorem parallel_exact_test : ParallelSound E <-> ProbePreserves E.
Proof.
  split; [intro r; exact (head_probe (parallel_head r))|].
  intro p. destruct (proj1 probe_exact p) as [inj|c].
  - exact (@safe_beta E wf inj).
  - exact (collapse_parallel c).
Qed.

Theorem head_exact_test : HeadPreserves E <-> ProbePreserves E.
Proof.
  split; [apply head_probe|].
  intro p. exact (parallel_head (proj2 parallel_exact_test p)).
Qed.

Theorem preservation_boundary :
  HeadPreserves E <-> safe_target U v = true \/ collapsed E.
Proof. rewrite head_exact_test, probe_exact, (safe_target_exact w add). reflexivity. Qed.

(** No malformed input or pattern rule is needed. The argument is a
    genuine sort, and the sole step is ordinary beta. *)
Theorem first_escape : vlevel_equiv v (VLSucc VLZero) ->
  VHasType E 1 [] (wrap generic) strat_bottom /\
  (forall pat, VWHRed E 1 pat [] (wrap generic) generic) /\
  ~ VHasType E 1 [] generic strat_bottom.
Proof.
  intro ev. split; [exact (generic_wrap wf (low_one w add ev))|].
  split; [intro pat; apply unwrap|]. intro t.
  exact (proj1 (proj2 (bounded_separation w add ev)) (proj1 (bottom_sort_test wf) t)).
Qed.
End Family.

(** Adding one equation can restore preservation by erasing all
    distinctions. No improvement in discrimination follows from this. *)
Theorem collapse_extension E : VEnvWF E ->
  exists F, venv_ordered E F /\ VEnvWF F /\ collapsed F /\ ParallelSound F.
Proof.
  intro wf. set (u := VLParam 0). set (d := selector_at 1 u).
  set (F := venv_add_defeq E d).
  assert (wf' : VEnvWF F) by
    exact (VEnvWF_add_defeq wf (@selector_at_wf E 1 u (Nat.lt_0_succ 0))).
  assert (c : collapsed F).
  { apply (proj1 (sort_test wf')). apply (proj1 (church_test wf')).
    eexists. exact (@VIsDefEq_extra0 F d wf' (or_introl eq_refl)). }
  exists F. exact (conj (venv_add_defeq_ordered E d)
    (conj wf' (conj c (collapse_parallel c)))).
Qed.

Print Assumptions one_probe.
Print Assumptions probe_exact.
Print Assumptions parallel_exact_test.
Print Assumptions head_exact_test.
Print Assumptions preservation_boundary.
Print Assumptions first_escape.
Print Assumptions collapse_extension.
