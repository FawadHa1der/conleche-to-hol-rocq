(** The first positive selector is an exact test for arbitrary arrow
    programs after a stable extension. On the safe side, pull the
    identity test back to the original injective theory, keeping the
    extra local context. No injectivity assumption on F is needed. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead StratChain StratGeneric ErasedRank Spectrum
  Elimination EliminationWitness Pullback Universal LabelledProgram.
From Grove Require Import SelectorPull.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma forbidden E U G : VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  ~ VHasType E U G witness strat_bottom.
Proof.
  intros wf inj wg ty.
  pose proof (strat_bottom_typed E U G) as bot.
  pose proof (VHasType_lam bot
    (@VHasType_bvar E U (strat_bottom::G) 0 _ (VLookupZero strat_bottom G))) as tr.
  destruct (@VIsDefEq_uniq_same E U G _ _ _ _ _ wf inj wg ty tr) as [v eq].
  destruct (@VIsDefEqU_forallE_inv E U G _ _ _ _ wf inj wg (ex_intro _ _ eq))
    as [[s imp] _].
  exact (@defeq_sort_forallE_inv E inj U G _ _ _ wg (ex_intro _ _ imp)).
Qed.

Theorem pull_forbidden E F U G : VEnvWF E -> DefEqInjectivity E -> Pull F E ->
  VCtxWF F U G -> ~VHasType F U G witness strat_bottom.
Proof.
  intros wf inj back wg h.
  destruct (back _ _ _ _ _ wg h) as (f&K&cm&wk&ty).
  unfold witness,strat_bottom in ty.
  rewrite !(cm_lam cm),!(cm_pi cm),!(cm_sort cm),!(cm_bvar cm) in ty.
  exact (forbidden wf inj wk ty).
Qed.

Section Relative.
Context {E F:VEnv} {W:nat} {v:VLevel} (w:vlevel_wf W v)
  (add:venv_add_induct venv_empty (Elim.decl W v)=Some E)
  (state:stable E F v).
Let wf := proj1 (proj2 (proj2 state)).

Theorem identity_exact U G : VCtxWF F U G ->
  (safe_target W v=false <-> VHasType F U G witness strat_bottom).
Proof.
  intro wg. split.
  - intro bad. destruct (unsafe_one w add bad) as [T h].
    assert (one:at_number F 1) by
      (exists T;exact (VEnvOrdered_preserve_VIsDefEq (proj1 state) h)).
    exact (@render_prop F wf one U G identity strat_bottom wg (le_n 1)
      (strat_bottom_typed F U G)).
  - intro test. destruct (safe_target W v) eqn:s;[|reflexivity]. exfalso.
    exact (pull_forbidden (VEnvDeclsWF_to_VEnvWF (Elim.step w add))
      (proj1 (safe_target_exact w add) s) (proj1 (proj2 state)) wg test).
Qed.

Theorem first : safe_target W v=false <-> at_number F 1.
Proof.
  split.
  - intro bad. destruct (unsafe_one w add bad) as [T h].
    exists T. exact (VEnvOrdered_preserve_VIsDefEq (proj1 state) h).
  - intro one. exact (proj2 (@identity_exact 0 [] I) (positive_witness wf one)).
Qed.

Theorem universal : safe_target W v=false <-> universal_programs F.
Proof.
  split.
  - intros bad U G t P wg sc p. exact (render_prop wf (proj1 first bad) wg sc p).
  - intro all. exact (proj2 (@identity_exact 0 [] I)
      (all 0 [] identity strat_bottom I (le_n 1) (strat_bottom_typed F 0 []))).
Qed.

Theorem labelled_exact : safe_target W v=false <-> labelled_programs F.
Proof. rewrite (labelled_iff_universal wf). exact universal. Qed.

Theorem loss : safe_target W v=false -> ~DefEqInjectivity F.
Proof.
  intros bad inj. exact (@witness_forbidden F 0 wf inj (proj1 (@identity_exact 0 [] I) bad)).
Qed.
End Relative.

Print Assumptions forbidden.
Print Assumptions pull_forbidden.
Print Assumptions identity_exact.
Print Assumptions first.
Print Assumptions universal.
Print Assumptions labelled_exact.
Print Assumptions loss.
