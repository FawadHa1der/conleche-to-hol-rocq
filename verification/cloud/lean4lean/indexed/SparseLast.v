(** A negative counterpart to each changed output. It agrees
    everywhere except where the fixed public input is zero. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF SparseGate SparseQueries.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition closed w :=
  VLMax (VLIMax (VLSucc VLZero) (input (length w))) (gates (pattern w)).

Lemma scope w : vlevel_wf (arity (length w)) (closed w) /\ depth (closed w) = 1.
Proof.
  split.
  - exact (conj (conj I (input_wf _)) (proj2 (output_wf (@pattern_scope w)))).
  - cbn [closed depth]. rewrite gates_depth,(proj2 (proj2 (proj2 (base (length w))))).
    reflexivity.
Qed.

Lemma zero_gate w xs : 0 < length w -> val xs (input (length w)) = 0 ->
  val xs (gates (pattern w)) = 0.
Proof.
  intros pos z. destruct (Nat.eq_dec (val xs (gates (pattern w))) 0) as [hit|ne];[assumption|].
  pose proof (@pattern_scope w) as sc.
  assert (m : In [(0,bits w 0)] (pattern w)).
  { unfold pattern. apply in_map_iff. exists 0. split;[reflexivity|apply in_seq;lia]. }
  pose proof (proj2 (@gates_high _ _ xs sc ltac:(lia)) _ m).
  pose proof (@disj_le (length w) _ xs (sc _ m)). lia.
Qed.

Theorem misses w : 0 < length w ->
  ~at_number (world_at (length w) (closed w)) 2 /\
  ~collapsed (world_at (length w) (closed w)).
Proof.
  intro pos. pose proof (installation (proj1 (scope w))) as ok.
  assert (no : ~crosses (fun _ => input (length w)) [(nameF,closed w)] 0).
  { intros (n & v & xs & [eq|[]] & lo & hi). injection eq as <- <-.
    assert (z : val xs (input (length w)) = 0) by lia.
    unfold closed in hi. cbn [vlevel_eval] in hi.
    rewrite z,(@zero_gate w xs pos z) in hi. exact (Nat.lt_irrefl _ hi). }
  unfold world_at. rewrite (rank_exact ok),(collapse_exact ok).
  unfold totalb. rewrite andb_true_iff,(all_spec ok).
  split;[intro h;apply no,h;lia|intros [all _];apply no,all].
Qed.

Lemma coincide w xs : 0 < val xs (input (length w)) ->
  val xs (changed w) = val xs (closed w).
Proof.
  unfold changed,baseline,closed. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct (val xs (input (length w)));[lia|reflexivity].
Qed.

Lemma positive w xs : 0 < length w ->
  val xs (changed w) <> val xs (baseline (length w)) ->
  0 < val xs (input (length w)).
Proof.
  intros pos diff. destruct (Nat.eq_dec (val xs (input (length w))) 0) as [z|nz];[|lia].
  pose proof (@zero_gate w xs pos z) as h.
  unfold changed in diff. cbn [vlevel_eval] in diff. rewrite h,Nat.max_0_r in diff. contradiction.
Qed.

Print Assumptions scope.
Print Assumptions zero_gate.
Print Assumptions misses.
Print Assumptions coincide.
Print Assumptions positive.
