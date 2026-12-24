(** Tight lower and upper bounds for each decision, with no output
    regularity promise. The public penalty input is fixed. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace SparseGate SparseQueries.
From Joint Require Import SparseCap SparseUpper SparseRank.
From Joint Require SparseConflictCost.

Definition rank_solver d n (t:machine n) :=
  forall v, vlevel_wf (arity d) v ->
    (run t v = true <-> at_number (world_at d v) 2).

Definition total_solver d n (t:machine n) :=
  forall v, vlevel_wf (arity d) v -> depth v <= 1 ->
    (run t v = true <-> collapsed (world_at d v)).

Theorem depth_one_rank d n h : 0 < d ->
  ((exists t:machine n, limited h t /\ computes d t) <->
    2^d+2 <= n /\ 2 <= h).
Proof.
  intro positive. split.
  - intros [t [cap ok]]. exact (conj (@SparseConflictCost.lower d n t positive ok)
      (@needed d n h t ok cap)).
  - intros [le hi]. exact (@enough d n h le hi).
Qed.

Theorem rank d n h : 0 < d ->
  ((exists t:machine n, limited h t /\ rank_solver d t) <->
    2^d+2 <= n /\ 2 <= h).
Proof.
  intro positive. split.
  - intros [t [cap ok]]. apply (proj1 (@depth_one_rank d n h positive)).
    exists t. split;[assumption|intros v wf _;apply ok,wf].
  - intros [le hi]. rewrite <-count in le. replace (length (words d)+2)
      with (S (S (length (words d)))) in le by lia.
    induction le as [|n le ih].
    + exists (decide_rank d). split;[exact (weaken hi (rank_safe d))|].
      intros v wf. exact (@upper_rank d v wf).
    + destruct ih as [t [a b]]. exists (query [] (fun _ => t)).
      split;[split;[constructor|auto]|exact b].
Qed.

Theorem total d n h : 0 < d ->
  ((exists t:machine n, limited h t /\ total_solver d t) <->
    2^d+1 <= n /\ 3 <= h).
Proof.
  intro positive. split.
  - intros [t [cap ok]]. apply (proj1 (@exact_collapse d n h positive)).
    exists t. split;[assumption|intros v wf dep;apply ok;auto;lia].
  - intros [le hi]. rewrite <-count,Nat.add_1_r in le.
    induction le as [|n le ih].
    + exists (decide d). split;[exact (weaken hi (safe d))|].
      intros v wf dep. exact (@upper d v wf dep).
    + destruct ih as [t [a b]]. exists (query [] (fun _ => t)).
      split;[split;[constructor|auto]|exact b].
Qed.

Print Assumptions depth_one_rank.
Print Assumptions rank.
Print Assumptions total.
