(** An exact decision procedure for the whole one-parameter dependent
    family. The least closed initial segment need not have a largest
    finite member. Even then, symbolic equality fails. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank Spectrum Unbounded Numerical StratClosed
  Universal LabelledProgram Escape ProgramEscape ProgramCollapse LimitDecl
  LimitTelescope LimitDependent LimitRaised FibreLevel FibreBound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition succeeds v u :=
  match ceiling u with Some k => reaches v k | None => false end.

Section Exact.
Context {v:VLevel} (w:vlevel_wf 1 v).
Let E := env v.
Let wf := VEnvDeclsWF_to_VEnvWF (history w).

Lemma successor k : at_number E k -> at_number E (vlevel_eval [k] v).
Proof.
  intro h. pose proof (strat_numeral_wf k) as ok.
  pose proof (proj2 (projections_iff wf ok)
    (proj1 (projections_untyped_iff wf ok) h)) as p.
  pose proof (@transfer v w 0 _ ok p) as t.
  pose proof (vlevel_inst_wf_any v (Forall_cons _ ok (Forall_nil _))) as wt.
  assert (s : equal_selectors E 0 (vlevel_inst [strat_numeral k] v)) by (eexists; exact t).
  pose proof (proj1 (selector_spectrum wf wt) s) as q.
  assert (c : ceiling (vlevel_inst [strat_numeral k] v) = Some (vlevel_eval [k] v))
    by (apply ceiling_some; exact (strat_subst_eval [k] v)).
  now rewrite c in q.
Qed.

Lemma reachable n : at_number E (orbit v n).
Proof.
  induction n as [|n h]; [exact (at_zero wf)|exact (successor h)].
Qed.

Theorem least_closed k : at_number E k <-> exists n, k <= orbit v n.
Proof.
  split.
  - intro h. apply (proj2 (orbit_exact k w)). intros b cap. exact (upper_bound cap h).
  - intros [n le]. exact (downward wf le (reachable n)).
Qed.

Theorem exact_test W u : vlevel_wf W u ->
  (equal_selectors E W u <-> succeeds v u = true).
Proof.
  intro wu. unfold E, succeeds. rewrite (selector_spectrum wf wu).
  destruct (ceiling u) as [k|].
  - fold E. rewrite (least_closed k), (reaches_iff k w). reflexivity.
  - split; [intro h; contradiction (no_total w h)|discriminate].
Qed.

Theorem numerical_iff : numerical E <-> vlevel_le (VLSucc a) v.
Proof.
  unfold E. rewrite (numerical_exact wf), <- (advances_iff w), <- (orbit_unbounded w).
  split; intros h k; [exact (proj1 (least_closed k) (h k))|exact (proj2 (least_closed k) (h k))].
Qed.

Theorem bounded_iff : ~ advances v -> forall k,
  at_number E k <-> k <= orbit v 2.
Proof.
  intros stop k. rewrite (least_closed k), <- (reaches_iff k w).
  unfold reaches. destruct (advances_dec v); [contradiction|apply Nat.leb_le].
Qed.

Theorem positive : 0 < vlevel_eval [0] v ->
  labelled_programs E /\ ~ DefEqInjectivity E /\
  ~ StratChain.SortedPiCancellation E /\ ~ HeadPreserves E.
Proof.
  intro pos. assert (one : at_number E 1) by
    (apply (proj2 (least_closed 1)); exists 1; exact pos).
  assert (all : universal_programs E) by exact (render_prop wf one).
  split; [exact (proj2 (labelled_iff_universal wf) all)|].
  split.
  - intro inj. pose proof (proj1 (projections_untyped_exact wf inj (strat_numeral_wf 1))
      one []) as bad. discriminate.
  - unfold E. rewrite (proj2 (program_cancellation wf all)), (proj1 (proj2 (program_preservation wf all))).
    exact (conj (no_total w) (no_total w)).
Qed.
End Exact.

Theorem plateau_exact k : at_number (env plateau) k <-> k <= 4.
Proof. exact (bounded_iff (proj1 two_steps_needed) (proj1 (proj2 two_steps_needed)) k). Qed.

Print Assumptions successor.
Print Assumptions reachable.
Print Assumptions least_closed.
Print Assumptions exact_test.
Print Assumptions numerical_iff.
Print Assumptions bounded_iff.
Print Assumptions positive.
Print Assumptions plateau_exact.
