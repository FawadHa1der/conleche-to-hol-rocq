(** A rank-two crossing on an inconsistent assignment. It cannot
    signal on any probe separating a consistent word. *)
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
From Joint Require Import SparseLast SparseLastCost.
From Joint Require AxisPrefix.

Definition inconsistent := VLIMax (VLSucc (pos 0)) (neg 0).
Definition lifted d := VLMax (baseline d) inconsistent.
Definition shut d := VLMax (VLIMax (VLSucc VLZero) (input d)) inconsistent.

Lemma scopes d : 0 < d ->
  vlevel_wf (arity d) (lifted d) /\ depth (lifted d) = 1 /\
  vlevel_wf (arity d) (shut d) /\ depth (shut d) = 1.
Proof.
  intro h.
  assert (w : vlevel_wf (arity d) inconsistent).
  { unfold arity,inconsistent,pos,neg. cbn [vlevel_wf]. intuition lia. }
  unfold lifted,shut. cbn [depth]. rewrite (proj1 (proj2 (base d))),
    (proj2 (proj2 (proj2 (base d)))).
  split;[exact (conj (proj1 (base d)) w)|]. split;[reflexivity|].
  exact (conj (conj (conj I (input_wf d)) w) eq_refl).
Qed.

Lemma conflict d xs : 0 < d -> val xs (lifted d) <> val xs (baseline d) ->
  0 < val xs (input d) /\ val xs a <= val xs (input d).
Proof.
  intro h. pose proof (@slots d 0 xs h) as bounds. cbv zeta in bounds.
  unfold lifted,inconsistent,baseline. cbn [vlevel_eval]. unfold vlevel_imax_nat.
  destruct (val xs (pos 0)),(val xs (neg 0));cbn beta iota zeta;lia.
Qed.

Lemma changed_only w xs :
  val xs (changed w) <> val xs (baseline (length w)) ->
  val xs (input (length w)) < val xs a.
Proof.
  intro diff. assert (gt : val xs (input (length w)) < val xs (gates (pattern w))).
  { unfold changed,baseline in diff. cbn [vlevel_eval] in diff. lia. }
  exact (proj1 (@gates_high _ _ xs (@pattern_scope w) gt)).
Qed.

Lemma up d : 0 < d -> rank_two (world_at d (lifted d)).
Proof.
  intro h. pose proof (installation (proj1 (@scopes d h))) as ok.
  apply (proj2 (rank_exact ok 2)). intros [|[|b]] lt;[| |lia].
  - exists nameF,(lifted d),[]. split;[now left|]. unfold leap,lifted,baseline.
    cbn [vlevel_eval]. rewrite (proj1 (proj2 (proj2 (base d)))). lia.
  - exists nameF,(lifted d),[1;1;1]. split;[now left|].
    assert (bound : val [1;1;1] (input d) <= 1).
    { pose proof (@AxisPrefix.cap (input d) [1;1;1] 1
        ltac:(intros [|[|[|[|i]]]];cbn;lia)).
      rewrite (proj2 (proj2 (proj2 (base d)))) in H. exact H. }
    split;[assumption|]. unfold lifted. cbn [vlevel_eval].
    change (2 <= Nat.max (val [1;1;1] (baseline d)) 2). apply Nat.le_max_r.
Qed.

Lemma down d : 0 < d -> ~rank_two (world_at d (shut d)).
Proof.
  intros h hit. pose proof (installation (proj1 (proj2 (proj2 (@scopes d h))))) as ok.
  destruct (proj1 (rank_exact ok 2) hit 0 ltac:(lia)) as (n & v & xs & [eq|[]] & lo & hi).
  injection eq as <- <-. pose proof (@slots d 0 xs h) as s. cbv zeta in s.
  assert (z : val xs (input d) = 0 /\ val xs (neg 0) = 0) by lia.
  unfold shut,inconsistent in hi. cbn [vlevel_eval] in hi.
  rewrite (proj1 z),(proj2 z) in hi. exact (Nat.lt_irrefl _ hi).
Qed.

Lemma same d xs : 0 < val xs (input d) -> val xs (lifted d) = val xs (shut d).
Proof.
  unfold lifted,baseline,shut. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct (val xs (input d));[lia|reflexivity].
Qed.

(** This extra adversary does not collapse. *)
Lemma bounded d : 0 < d -> ~collapsed (world_at d (lifted d)).
Proof.
  intro h. destruct (@scopes d h) as (wf & dep & _).
  pose proof (installation wf) as ok.
  unfold world_at. rewrite (collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(escape_spec ok).
  intros [_ (n & v & xs & [eq|[]] & hit)]. injection eq as <- <-.
  unfold gap in hit. rewrite dep in hit.
  pose proof (@slots d 0 xs h) as s. cbv zeta in s.
  unfold lifted,inconsistent,baseline in hit. cbn [vlevel_eval] in hit.
  unfold vlevel_imax_nat in hit. destruct (val xs (neg 0));lia.
Qed.

Print Assumptions scopes.
Print Assumptions conflict.
Print Assumptions changed_only.
Print Assumptions up.
Print Assumptions down.
Print Assumptions same.
Print Assumptions bounded.
