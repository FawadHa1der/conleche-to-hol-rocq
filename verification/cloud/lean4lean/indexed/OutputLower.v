(** The same reference transcript must cover every input repair and
    every output support. The two additional rejection tests are
    needed even if the procedure interleaves its queries adaptively. *)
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
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

From Joint Require Import WindowLower WindowExact WindowExactCount.

From Joint Require WindowExactLower.
From Joint Require Import MarkerCount MarkerWorld.
From Joint Require MarkerRepair MarkerSplit.
From Joint Require Import MarkerModel.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation goal := WindowExactLower.goal.

From Joint Require MarkerLower.
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise.

From Joint Require OutputCount.
From Joint Require Import OutputMark.

From Joint Require Import OutputRepair OutputDetect.

Definition outside_on h k xs := negb (val xs (outside h k)=?0).

Lemma split_length h k qs :
  length (filter (outside_on h k) qs)+
  length (filter (fun xs => negb (outside_on h k xs)) qs)=length qs.
Proof.
  induction qs as [|x qs ih];[reflexivity|].
  cbn [filter length]. destruct (outside_on h k x);cbn [negb length];lia.
Qed.

Section Lower.
Variables (h k n:nat) (t:strategy n).
Hypothesis pos : 0<h.
Hypothesis good : WinnerGame.solves (h+k) t.

Lemma outer_count :
  2*(2^h-1)*(2^k-1)<=length (filter (outside_on h k) (paid h k t false)).
Proof.
  rewrite <-OutputCount.outer_size.
  apply (@pack _ _ (fun w xs => code (width h k) xs=w) _
    (OutputCount.outer_nodup h k) ltac:(intros;congruence)).
  intros w mem.
  pose proof (proj1 (proj1 (OutputCount.outer_spec h k w) mem)) as len.
  destruct (@output_needed h k n t pos good _ (@outer_scoped h k w len)
    (fun xs => proj1 (@outer_hit h k w xs len)) (@repair_outer h k w mem))
    as [xs [inset diff]].
  destruct (proj2 (@outer_hit h k w xs len) diff) as [eq live].
  exists xs. split;[|exact eq]. apply filter_In. split;[exact inset|].
  unfold outside_on. now apply negb_true_iff,Nat.eqb_neq.
Qed.

Lemma inner_count :
  2^h-2<=length (filter (fun xs => negb (outside_on h k xs)) (paid h k t false)).
Proof.
  rewrite <-OutputCount.inner_size.
  apply (@pack _ _ (fun w xs => code h xs=w) _
    (OutputCount.inner_nodup h) ltac:(intros;congruence)).
  intros w mem.
  pose proof (proj1 (proj1 (OutputCount.inner_spec h w) mem)) as len.
  destruct (@output_needed h k n t pos good _ (@inner_scoped h k w len)
    (fun xs => proj1 (@inner_hit h k w xs len)) (@repair_inner h k w mem))
    as [xs [inset diff]].
  destruct (proj2 (@inner_hit h k w xs len) diff) as [eq quiet].
  exists xs. split;[|exact eq]. apply filter_In. split;[exact inset|].
  unfold outside_on. now rewrite quiet.
Qed.

Theorem outputs : 2*(2^h-1)*(2^k-1)+(2^h-2)<=length (paid h k t false).
Proof.
  rewrite <-(split_length h k (paid h k t false)).
  apply Nat.add_le_mono;[apply outer_count|apply inner_count].
Qed.

Theorem both : amount h k + (2*(2^h-1)*(2^k-1)+(2^h-2)) + 3 <= n.
Proof.
  pose proof (@inputs h k n t pos good).
  pose proof outputs. pose proof (budget h k t). lia.
Qed.

End Lower.

Print Assumptions outer_count.
Print Assumptions inner_count.
Print Assumptions outputs.
Print Assumptions both.
