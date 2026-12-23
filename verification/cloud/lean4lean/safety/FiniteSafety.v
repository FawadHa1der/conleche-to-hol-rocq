(** Read the finite source classification back through the reduction.
    The five diverging source programs yield the five safe inputs.
    The quantification below is by source syntax. *)
From Stdlib Require Import List Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead StratChain Elimination Stuck
  Compatible Strategy Enumerate Duplicators Small Census.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Finite.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (Elim.decl U v) = Some E)
  (ev:vlevel_equiv v (VLSucc VLZero))
  {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (bounds:between E pat R).

Theorem finite_failure t : Arrows.scoped 0 t -> nodes t <= 11 ->
  (loses E R (check_run t) <-> ~ In t exceptions).
Proof. intros sc sz. rewrite (loses_exact w add ev bounds sc). now apply small_iff. Qed.

Theorem finite_preservation t P :
  Arrows.scoped 0 t -> nodes t <= 11 -> VHasType E 0 [] P (VSort VLZero) ->
  (keeps E R P (check_run t) <-> In t exceptions).
Proof.
  intros sc sz p. rewrite (keeps_exact w add ev bounds sc p), (small_invariant sc sz).
  rewrite <- exception_list, filter_In, inputs_spec. tauto.
Qed.

Theorem least_safe_outside P k : VHasType E 0 [] P (VSort VLZero) ->
  ((exists t, Arrows.scoped 0 t /\ nodes t <= k /\
      keeps E R P (check_run t) /\ perpetual t = false) <-> 12 <= k).
Proof.
  intro p. rewrite <- least_missed.
  split; intros [t [sc [le [h miss]]]]; exists t; repeat split; try assumption.
  - exact (proj1 (keeps_exact w add ev bounds sc p) h).
  - exact (proj2 (keeps_exact w add ev bounds sc p) h).
Qed.
End Finite.

Print Assumptions finite_failure.
Print Assumptions finite_preservation.
Print Assumptions least_safe_outside.
