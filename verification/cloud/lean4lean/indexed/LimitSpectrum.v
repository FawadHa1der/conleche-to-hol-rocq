(** Proof irrelevance promotes an equality at level u to one at its
    successor. The two computations have distinct constructor heads. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank Spectrum Unbounded Numerical StratClosed
  Universal LabelledProgram Escape ProgramEscape ProgramCollapse LimitDecl
  LimitHistory LimitErase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma compute_left W v : vlevel_wf W v ->
  VIsDefEq E W [] (call v (P v) (L v)) (P (VLSucc v)) (T (VLSucc v)).
Proof.
  intro w. exact (@VDF_extra E W [] left [v] (or_intror (or_introl eq_refl))
    (Forall_cons v w (Forall_nil _)) eq_refl).
Qed.

Lemma compute_right W v : vlevel_wf W v ->
  VIsDefEq E W [] (call v (Q v) (R v)) (Q (VLSucc v)) (T (VLSucc v)).
Proof.
  intro w. exact (@VDF_extra E W [] right [v] (or_introl eq_refl)
    (Forall_cons v w (Forall_nil _)) eq_refl).
Qed.

Lemma coalesce W v : vlevel_wf W v -> projections_equal E W v ->
  VIsDefEq E W [] (L v) (R v) (lTy v).
Proof.
  intros w eq. pose proof (VDF_appDF (tb w []) eq) as fibre.
  exact (VDF_proofIrrel (VIsDefEq_refl_l fibre) (tl w [])
    (VDF_defeqDF (VDF_symm fibre) (tr w []))).
Qed.

Theorem promote W v : vlevel_wf W v ->
  projections_equal E W v -> projections_equal E W (VLSucc v).
Proof.
  intros w eq. exact (VDF_trans (VDF_symm (compute_left w))
    (VDF_trans (VDF_appDF (VDF_appDF (tf w []) eq) (coalesce w eq))
      (compute_right w))).
Qed.

Lemma every_projection n : projections_equal E 0 (strat_numeral n).
Proof.
  induction n as [|n ih].
  - pose proof (strat_numeral_wf 0) as w.
    exact (proj2 (projections_iff wf w) (proj1 (projections_untyped_iff wf w) (at_zero wf))).
  - exact (promote (strat_numeral_wf n) ih).
Qed.

Theorem every_number n : at_number E n.
Proof. exists (T (strat_numeral n)). exact (every_projection n). Qed.

Theorem exact_spectrum W v : vlevel_wf W v ->
  (equal_selectors E W v <-> exists k, ceiling v = Some k).
Proof.
  intro w. split; [exact (selector_bound w)|].
  intros [k c]. rewrite (selector_spectrum wf w), c. exact (every_number k).
Qed.

Theorem not_total : ~ collapsed E.
Proof.
  intro c. apply limit_symbolic_fails.
  exact (proj2 (@selector_spectrum E 1 a wf (le_n 1)) c).
Qed.

Theorem numerical_history :
  VEnvDeclsWF [VDInduct decl] E /\ numerical E /\ ~ collapsed E /\
  ~ equal_selectors E 1 a /\ labelled_programs E /\
  ~ StratChain.SortedPiCancellation E /\ ~ HeadPreserves E.
Proof.
  assert (all : universal_programs E) by exact (render_prop wf (every_number 1)).
  split; [exact history|]. split; [exact (all_numerical wf every_number)|].
  split; [exact not_total|]. split; [exact limit_symbolic_fails|].
  split; [exact (proj2 (labelled_iff_universal wf) all)|].
  rewrite (proj2 (program_cancellation wf all)), (proj1 (proj2 (program_preservation wf all))).
  exact (conj not_total not_total).
Qed.

Print Assumptions compute_left.
Print Assumptions compute_right.
Print Assumptions coalesce.
Print Assumptions promote.
Print Assumptions every_projection.
Print Assumptions every_number.
Print Assumptions exact_spectrum.
Print Assumptions not_total.
Print Assumptions numerical_history.
