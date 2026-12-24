(** Classify the entire numerical spectrum of a penalty row from
    its value at ones, one further diagonal and its collapse status. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF ZeroFace SparseGate
  SparseQueries SparseLast SparseLastCost SparseCap SparseUpper SparseRank.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import PenaltyRay PenaltyUpper PenaltyCut.

Lemma diagonal d v b : vlevel_wf (arity d) v -> 0 < b -> 0 < val (ones d) v ->
  let c := val (ones d) v in
  (b < val (line d b) v <-> b < c \/ c < val (line d c) v).
Proof.
  intros wf pos start. cbv zeta.
  pose proof (proj2 (@project d v b _ wf pos start)).
  pose proof (proj2 (@project d v _ b wf start pos)).
  pose proof (@upward d v b wf pos). lia.
Qed.

Lemma successor d v b : vlevel_wf (arity d) v -> 0 < b ->
  (at_number (world_at d v) (S b) <->
   0 < val [1] v /\ (b < val (line d b) v \/ exists w, In w (words d) /\ carries d w v)).
Proof.
  intros wf pos. pose proof (installation wf) as ok.
  rewrite <- (@cut d v b wf pos), <- (first wf).
  unfold world_at. rewrite (rank_exact ok). split.
  - intro up. split;apply up;lia.
  - intros [start hit] [|a] le;[assumption|].
    apply (@cut d v (S a) wf ltac:(lia)). apply (@cut d v b wf pos) in hit.
    destruct hit as [rise|go];[left|now right].
    pose proof (proj2 (@project d v b (S a) wf pos ltac:(lia))).
    pose proof (@upward d v (S a) wf ltac:(lia)). lia.
Qed.

Definition infinite d v :=
  let c := val (ones d) v in c < val (line d c) v \/ collapsed (world_at d v).

Theorem spectrum d v k : vlevel_wf (arity d) v ->
  (at_number (world_at d v) k <->
   k = 0 \/ (0 < val [1] v /\ (k <= val (ones d) v \/ infinite d v))).
Proof.
  intro wf. pose proof (installation wf) as ok. destruct k as [|[|b]].
  - unfold world_at. rewrite (rank_exact ok). split;[tauto|intros _ a lt;lia].
  - unfold world_at. rewrite (rank_exact ok). split.
    + intro all. pose proof (proj1 (first wf) (all 0 (le_n _))) as start.
      right. split;[exact start|left;exact (@start_pos d v wf start)].
    + intros [bad|[start _]];[lia|]. intros [|a] le;[now apply first|lia].
  - rewrite (@successor d v (S b) wf ltac:(lia)). unfold infinite.
    rewrite (PenaltyRay.ray wf).
    destruct (lt_dec 0 (val [1] v)) as [start|bad];[|intuition lia].
    rewrite (@diagonal d v (S b) wf ltac:(lia) (@start_pos d v wf start)).
    intuition lia.
Qed.

Theorem all_ranks d v : vlevel_wf (arity d) v ->
  (numerical (world_at d v) <-> 0 < val [1] v /\ infinite d v).
Proof.
  intro wf. pose proof (VEnvDeclsWF_to_VEnvWF (trace (installation wf))) as valid.
  rewrite (numerical_exact valid). split.
  - intro all. specialize (all (S (val (ones d) v))).
    apply (spectrum _ wf) in all. intuition lia.
  - intros [start up] j. apply (spectrum _ wf). tauto.
Qed.

Theorem selectors d v W u : vlevel_wf (arity d) v -> vlevel_wf W u ->
  (equal_selectors (world_at d v) W u <->
   match ceiling u with
   | None => collapsed (world_at d v)
   | Some k => k = 0 \/ (0 < val [1] v /\ (k <= val (ones d) v \/ infinite d v))
   end).
Proof.
  intros wf sc. pose proof (VEnvDeclsWF_to_VEnvWF (trace (installation wf))) as valid.
  rewrite (selector_spectrum valid sc). destruct (ceiling u);[apply spectrum,wf|reflexivity].
Qed.

Print Assumptions diagonal.
Print Assumptions successor.
Print Assumptions spectrum.
Print Assumptions all_ranks.
Print Assumptions selectors.
