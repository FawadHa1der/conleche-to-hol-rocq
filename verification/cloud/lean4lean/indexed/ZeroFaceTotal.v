(** If each output parameter dominates its own value on at least
    one side of the row, escape reduces to an axis test. It suffices
    to reach the origin input of an escaping row. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.

Definition cleanb (J:ranks) (K:width) (rs:list entry) :=
  forallb (fun p => clean (S (K (fst p))) (J (fst p)) (snd p)) rs.

Definition possible (J:ranks) (K:width) (rs:list entry) :=
  existsb (fun p => exitb (S (K (fst p))) (J (fst p)) (snd p)) rs.

Definition enabled (J:ranks) (K:width) (rs:list entry) :=
  existsb (fun p => exitb (S (K (fst p))) (J (fst p)) (snd p) &&
    reaches J K rs (val [] (J (fst p)))) rs.

Section Block.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.

Lemma prefix k : reaches J K rs k = true <-> at_number E k.
Proof.
  unfold E,reaches. rewrite (rank_exact ok),forallb_forall. split.
  - intros h b m. destruct (Nat.le_gt_cases b (limit rs)).
    + apply (cross_spec ok),h,in_seq. lia.
    + apply persistent;[lia|]. apply (cross_spec ok),h,in_seq. lia.
  - intros h b m. apply in_seq in m. apply (cross_spec ok),h. lia.
Qed.

Theorem trigger n v : In (n,v) rs -> exitb (S (K n)) (J n) v = true ->
  at_number E (val [] (J n)) -> collapsed E.
Proof.
  intros mem yes r. destruct (@route (S (K n)) (J n) v yes) as [i [_ axis]].
  apply (activation ok).
  - apply (proj2 (numerical_iff ok)),(proj2 (all_spec ok)). intro b.
    destruct (Nat.lt_ge_cases b (val [] (J n))) as [lo|hi].
    + exact (proj1 (rank_exact ok _) r b lo).
    + exists n,v,(ray i (S b)). split;[assumption|]. specialize (axis (S b)). unfold leap. lia.
  - exists n,v,(ray i (S (val [] (J n) + depth v))). split;[assumption|].
    specialize (axis (S (val [] (J n) + depth v))). unfold gap. lia.
Qed.

Theorem sound : enabled J K rs = true -> collapsed E.
Proof.
  unfold enabled. rewrite existsb_exists. intros [[n v] [m y]].
  apply andb_true_iff in y as [p q]. exact (trigger m p (proj1 (prefix _) q)).
Qed.

Hypothesis c : cleanb J K rs = true.

Theorem exact : collapsed E <-> enabled J K rs = true.
Proof.
  split;[|apply sound]. intro h. apply (proj1 (collapse_exact ok)) in h.
  unfold totalb in h. rewrite andb_true_iff in h. destruct h as [all e].
  destruct (proj1 (escape_spec ok) e) as (n & v & xs & m & g).
  unfold enabled. apply existsb_exists. exists (n,v). split;[exact m|].
  apply andb_true_iff. cbn [fst snd]. split.
  - unfold cleanb in c. rewrite forallb_forall in c.
    apply (proj2 (@exit_exact (S (K n)) (J n) v (proj2 (proj2 ok n v m)) (c (n,v) m))).
    now exists xs.
  - apply (proj2 (prefix _)),(proj2 (rank_exact ok _)). intros b _. exact (proj1 (all_spec ok) all b).
Qed.

Theorem seeded : (forall n v, In (n,v) rs -> val [] (J n) <= seed J rs) ->
  (collapsed E <-> possible J K rs = true).
Proof.
  intro low. rewrite exact. unfold possible,enabled. rewrite !existsb_exists. split.
  - intros [p [m t]]. exists p. apply andb_true_iff in t. tauto.
  - intros [[n v] [m t]]. exists (n,v). split;[assumption|]. apply andb_true_iff.
    split;[assumption|]. apply (proj2 (prefix _)).
    apply (downward (VEnvDeclsWF_to_VEnvWF (trace ok)) (low n v m) (reached ok)).
Qed.

Theorem grounded : (forall n v, In (n,v) rs -> val [] (J n) = 0) ->
  (collapsed E <-> fast J K rs = true).
Proof.
  intro z. split;[|apply (shortcut ok)]. rewrite exact. unfold enabled,fast.
  rewrite !existsb_exists. intros [[n v] [m t]]. exists (n,v). split;[exact m|].
  apply andb_true_iff in t as [p _]. cbn [fst snd] in *.
  destruct (@route (S (K n)) (J n) v p) as [i [_ a]].
  apply (proj2 (@unlimited (S (K n)) (J n) v (proj2 (proj2 ok n v m)))).
  intro k. exists (ray i k). rewrite (proj1 (a k)),(z n v m). exact (conj eq_refl (proj2 (a k))).
Qed.

Theorem one_row : (forall n v, In (n,v) rs -> val [] (J n) = 0) ->
  collapsed E ->
  exists n v, In (n,v) rs /\ valid J K [(n,v)] /\ collapsed (world J K [(n,v)]).
Proof. intros z h. exact (ZeroFaceBlock.single ok (proj1 (grounded z) h)). Qed.
End Block.

Print Assumptions prefix.
Print Assumptions trigger.
Print Assumptions sound.
Print Assumptions exact.
Print Assumptions seeded.
Print Assumptions grounded.
Print Assumptions one_row.
