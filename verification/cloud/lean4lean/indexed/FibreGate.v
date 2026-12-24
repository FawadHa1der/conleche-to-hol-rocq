(** Compare the executable output with the very same telescope
    at the successor motive. Only the former can be admitted. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import GenericRank Spectrum Unbounded Numerical StratClosed
  LabelledProgram Escape LimitGate LimitDecl LimitTelescope LimitDependent
  LimitProject LimitRaised FibreBound FibreSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem accepted n recs ds :
  attempt n recs = Accept ds ->
  2 <= n /\ ds = block /\ project ds = Some (decl VLZero) /\
  VEnvDeclsWF [VDInduct (decl VLZero)] (env VLZero) /\
  DefEqInjectivity (env VLZero) /\
  (forall W u, vlevel_wf W u ->
    (equal_selectors (env VLZero) W u <-> vlevel_equiv u VLZero)).
Proof.
  intro h. destruct (recursors_forced h) as [fuel blockeq].
  split; [exact fuel|]. split; [exact blockeq|]. split; [exact (project_admitted h)|].
  split; [exact (@history VLZero I)|]. split; [exact small_injective|].
  intros W u wu. exact (projections_untyped_exact
    (VEnvDeclsWF_to_VEnvWF (@history VLZero I)) small_injective wu).
Qed.

Theorem raised_only :
  (forall n, attempt n [raised] = failure n) /\
  project [raised;ctorL;ctorR;indB] = Some (decl (VLSucc a)) /\
  VEnvDeclsWF [VDInduct (decl (VLSucc a))] high /\
  numerical high /\ ~ collapsed high /\ ~ equal_selectors high 1 a /\
  labelled_programs high /\ ~ DefEqInjectivity high /\
  ~ StratChain.SortedPiCancellation high /\ ~ HeadPreserves high.
Proof.
  pose proof (le_n 1 : vlevel_wf 1 (VLSucc a)) as w.
  split; [intro n;exact (proj1 (proj2 (rejected n)))|].
  split; [exact project_raised|]. split; [exact (history w)|].
  split; [exact (proj1 high_unsafe)|]. split; [exact (no_total w)|].
  split; [exact (no_symbolic w)|]. exact (positive w (le_n 1)).
Qed.

Print Assumptions accepted.
Print Assumptions raised_only.
