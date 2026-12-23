(** The observable preservation failure has an exact window for the
    inductives with a positive elimination target. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead Scope StratChain Elimination
  ErasedRank Spectrum Universal Stuck Halting Observe Compatible Strategy
  TwoSafety TwoBound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section History.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (Elim.decl U v) = Some E).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).

Theorem endpoint_threshold : untypable E stuck <-> bounded_by v 2.
Proof.
  split; [|intro b; exact (two_stuck (two_factor w add b))].
  intro bad. destruct (@bounded_dec v) as [b|high]; [assumption|]. exfalso.
  exact (bad _ (@third_stuck E wf (proj1 (high_iff w add) high) 0 [] _ I (strat_bottom_typed E 0 []))).
Qed.

Context (pos:safe_target U v = false)
  {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (bounds:Strategy.between E pat R)
  {t:tm unit} (sc:Arrows.scoped 0 t).
Let one := unsafe_one w add pos.

Theorem failure_threshold :
  loses E R (check_run t) <-> wh_halts t /\ bounded_by v 2.
Proof. now rewrite (failure_law wf one bounds sc), endpoint_threshold. Qed.

Theorem preservation_threshold P : VHasType E 0 [] P (VSort VLZero) ->
  (keeps E R P (check_run t) <-> (wh_halts t -> at_number E 3)).
Proof.
  intro p. rewrite (safety_law wf one bounds sc p). split.
  - intros safe h. apply (high_iff w add).
    intro b. exact (proj2 endpoint_threshold b _ (safe h)).
  - intros big h. exact (@third_stuck E wf (big h) 0 [] _ I p).
Qed.
End History.

Print Assumptions endpoint_threshold.
Print Assumptions failure_threshold.
Print Assumptions preservation_threshold.
