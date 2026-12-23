(** A reusable way of checking an inductive computation rule. Replace
    the last fresh constant and its one equation by an ordinary definition
    at precisely the declared signature. Equality of theories is proved
    on arbitrary typed judgments, including those mentioning the name. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import PullTrace PureMoreTransport.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma switch_rule P d r :
  VEnvWF (venv_add_defeq P r) ->
  Derivable (venv_add_defeq P r) d ->
  IncludedTheory (venv_add_defeq P d) (venv_add_defeq P r).
Proof.
  intros wf h. apply theory_inclusion; [exact wf|intros c ci k;exact k|].
  intros df [->|old]; [exact h|].
  exact (@VIsDefEq_extra0 _ df wf (or_intror old)).
Qed.

(** No restriction on earlier equations. It suffices to establish the
    two implications after adjoining the respective rules. *)
Theorem replacement N P dv r :
  VEnvWF N -> VDefValWF N dv ->
  venv_add_const N (vdv_name dv) (vdv_to_constant dv) = Some P ->
  VEnvWF (venv_add_defeq P r) ->
  (forall R, VEnvWF (venv_add_defeq P R) ->
    (Derivable (venv_add_defeq P R) r <->
     Derivable (venv_add_defeq P R) (vdef_to_defeq dv))) ->
  SameTheory (venv_add_defeq P (vdef_to_defeq dv)) (venv_add_defeq P r) /\
  (DefEqInjectivity N -> DefEqInjectivity (venv_add_defeq P r)).
Proof.
  intros wf ty add wr both.
  pose proof (proj1 (VDeclWF_wf wf (VDeclWF_def ty add))) as wd.
  assert (same : SameTheory (venv_add_defeq P (vdef_to_defeq dv)) (venv_add_defeq P r)).
  { split.
    - apply switch_rule; [exact wr|]. apply (proj1 (both _ wr)).
      exact (@VIsDefEq_extra0 _ _ wr (or_introl eq_refl)).
    - apply switch_rule; [exact wd|]. apply (proj2 (both _ wd)).
      exact (@VIsDefEq_extra0 _ _ wd (or_introl eq_refl)). }
  split; [exact same|]. intro inj.
  exact (same_theory_preserves wd wr same (DefEqInjectivity_add_def wf inj ty add)).
Qed.

Print Assumptions switch_rule.
Print Assumptions replacement.
