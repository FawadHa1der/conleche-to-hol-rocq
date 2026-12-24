(** The reference input misses one cut only. Its output escapes.
    Each one-unit edit repairs that cut, with the output fixed. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.

Definition stage d u := world (fun _ => u) (fun _ => d) [(nameF,output d)].

Lemma setup d u : vlevel_wf (S d) u ->
  valid (fun _ => u) (fun _ => d) [(nameF,output d)].
Proof.
  intro wf. split.
  - cbn. repeat constructor;cbn;intuition discriminate.
  - intros n z [eq|[]]. injection eq as <- <-. split;[exact wf|].
    split;[exact (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _))|].
    split;[exact (proj1 (valid_pair d [] 0))|].
    exact (proj2 (proj2 (@formed (S d) d (VLParam d) ltac:(lia) (le_n _)))).
Qed.

Lemma barrier d xs : 0 < d -> ~leap (reference d) (output d) (S d) xs.
Proof.
  intros pos [lo hi]. unfold output in hi. cbn [vlevel_eval] in hi.
  rewrite strat_numeral_eval in hi. destruct (signal d xs (VLParam d)) as [opened closed].
  destruct (list_eq_dec Bool.bool_dec (code d xs) (repeat true d)) as [eq|ne].
  - pose proof (proj2 (opened eq) pos).
    rewrite payment,eq,SupportLadder.full in lo by lia. lia.
  - specialize (closed ne). destruct (Nat.eq_dec (val xs (peak d)) 0);[lia|].
    rewrite payment in hi,lo by lia. lia.
Qed.

Lemma rises d t : exists xs, val xs (reference d) <= S (S d) /\ t <= val xs (output d).
Proof.
  set (xs := SupportLadder.slots (repeat true d) 1 ++ [t]). exists xs.
  destruct (SupportLadder.assignment (repeat true d) (le_n 1) [t]) as [m [le _]].
  rewrite repeat_length in m,le. fold xs in m,le.
  pose proof (proj1 (proj1 (signal d xs (VLParam d)) m)) as hi.
  assert (atd : val xs (VLParam d) = t).
  { unfold xs. cbn [vlevel_eval].
    replace d with (length (SupportLadder.slots (repeat true d) 1)) at 1
      by now rewrite SupportLadder.width_slots,repeat_length. apply nth_middle. }
  split.
  - unfold reference. cbn [vlevel_eval]. rewrite SupportLadder.price,m,SupportLadder.full.
    unfold vlevel_imax_nat. destruct (val xs (peak d));lia.
  - unfold output. cbn [vlevel_eval]. lia.
Qed.

Lemma remaining d b : b <> S d -> exists xs, leap (reference d) (output d) b xs.
Proof.
  intro ne. destruct (lt_dec b (S d)).
  - assert (low : val [] (peak d) = 0).
    { clear ne l. induction d;[reflexivity|]. cbn [peak vlevel_eval].
      rewrite nth_overflow by (cbn;lia). lia. }
    exists []. split.
    + unfold reference. cbn [vlevel_eval]. rewrite low. cbn [vlevel_imax_nat]. lia.
    + unfold output. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia.
  - destruct (rises d (S b)) as [xs [lo hi]]. exists xs. split;lia.
Qed.

Theorem rejected d : 0 < d ->
  ~at_number (stage d (reference d)) (S (S d)) /\ ~collapsed (stage d (reference d)).
Proof.
  intro pos. pose proof (setup (proj1 (valid_pair d [] 0))) as ok.
  assert (no : ~crosses (fun _ => reference d) [(nameF,output d)] (S d)).
  { intros (n & y & xs & [eq|[]] & hi). injection eq as <- <-. exact (barrier pos hi). }
  unfold stage. rewrite (rank_exact ok),(collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok). split;[intro all;apply no,all;lia|intros [all _];apply no,all].
Qed.

Theorem accepted d w i : length w = d -> w <> repeat true d -> In i (positions w) ->
  at_number (stage d (edit d w i)) (S (S d)) /\ collapsed (stage d (edit d w i)).
Proof.
  intros <- ne mem. set (d := length w).
  pose proof (setup (proj2 (valid_pair d w i))) as ok.
  assert (all : forall b, crosses (fun _ => edit d w i) [(nameF,output d)] b).
  { intro b. destruct (Nat.eq_dec b (S d)) as [->|other].
    - destruct (repairs ne mem) as [xs hi]. exists nameF,(output d),xs. now split;[left|].
    - destruct (remaining other) as [xs [lo hi]]. exists nameF,(output d),xs.
      split;[now left|]. pose proof (falls d w i xs). split;lia. }
  unfold stage. rewrite (rank_exact ok),(collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok),(escape_spec ok). repeat split;auto.
  destruct (rises d (S (S (S d) + depth (output d)))) as [xs [lo hi]].
  exists nameF,(output d),xs. split;[now left|]. unfold gap. pose proof (falls d w i xs). lia.
Qed.

Print Assumptions setup.
Print Assumptions barrier.
Print Assumptions rises.
Print Assumptions remaining.
Print Assumptions rejected.
Print Assumptions accepted.
