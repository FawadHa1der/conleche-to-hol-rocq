(** Add a single unit at a chosen support. The imax against the
    block peak suppresses even the constant term at the origin. *)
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

Definition bonus d w :=
  VLIMax (VLSucc (mark w (peak d))) (peak d).

Definition outer_bonus h k w :=
  VLIMax (bonus (width h k) w) (outside h k).

Definition inner_bonus h w := bonus h w.

Lemma formed_bonus U d w : d<=U -> length w=d -> vlevel_wf U (bonus d w).
Proof.
  intros le len. pose proof (proj1 (@formed U d VLZero le I)) as wf.
  split;[apply marked;[lia|exact wf]|exact wf].
Qed.

Lemma value d w xs : length w=d ->
  val xs (bonus d w)<= S (val xs (reference d)) /\
  (val xs (reference d)<val xs (bonus d w) ->
    code d xs=w) /\
  (0<val xs (peak d) -> code d xs=w ->
    val xs (bonus d w)=S (val xs (reference d))).
Proof.
  intro len. pose proof (@locate w xs (peak d) ltac:(rewrite len;lia)) as test.
  rewrite len in test. unfold bonus,reference,SupportLadder.input.
  cbn [vlevel_eval]. pose proof (@grows d xs (peak d) (le_n _)).
  destruct test as [cap [hit rise]]. unfold vlevel_imax_nat.
  destruct (val xs (peak d));[intuition lia|].
  split;[lia|]. split;[intro;apply hit;lia|]. intros _ eq. specialize (rise eq). lia.
Qed.

Lemma sample d w n : length w=d -> w<>repeat false d -> weight w<n ->
  let xs := SupportLadder.slots w (n-weight w) ++ [] in
  length xs=d /\ code d xs=w /\ val xs (reference d)=S n /\ val xs (bonus d w)=S (S n).
Proof.
  intros len active lt xs.
  destruct (@SupportLadder.assignment w (n-weight w) ltac:(lia) []) as [eq [_ top]].
  fold xs in eq,top. rewrite len in eq,top. specialize (top active).
  assert (pos : 0<val xs (peak d)) by lia.
  rewrite (proj2 (proj2 (@value d w xs len)) pos eq),(@payment d xs pos),eq,top.
  unfold xs. rewrite length_app,SupportLadder.width_slots,len. cbn [length]. intuition lia.
Qed.

Lemma outer_scoped h k w : length w=width h k ->
  vlevel_wf (width h k) (outer_bonus h k w).
Proof.
  intro len. split;[apply formed_bonus;lia|apply outside_wf;unfold width;lia].
Qed.

Lemma inner_scoped h k w : length w=h ->
  vlevel_wf (width h k) (inner_bonus h w).
Proof. intro len. apply formed_bonus;unfold width;lia. Qed.

Lemma outer_hit h k w xs : length w=width h k ->
  val xs (outer_bonus h k w)<= S (val xs (base h k)) /\
  (val xs (base h k)<val xs (outer_bonus h k w) ->
    code (width h k) xs=w /\ val xs (outside h k)<>0).
Proof.
  intro len. destruct (@value (width h k) w xs len) as [cap [hit _]].
  pose proof (GuardDrop.covers (width h k) xs).
  pose proof (@outside_le h k (width h k) xs ltac:(unfold width;lia)).
  unfold outer_bonus,base,WindowWorld.base,wrap. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct (val xs (outside h k));[intuition lia|].
  split;[lia|]. intro. split;[apply hit;lia|lia].
Qed.

Lemma inner_hit h k w xs : length w=h ->
  val xs (inner_bonus h w)<= S (val xs (base h k)) /\
  (val xs (base h k)<val xs (inner_bonus h w) ->
    code h xs=w /\ val xs (outside h k)=0).
Proof.
  intro len. destruct (@value h w xs len) as [cap [hit _]].
  unfold inner_bonus,base,WindowWorld.base,wrap. cbn [vlevel_eval].
  split;[lia|]. intro high. split;[apply hit;lia|].
  destruct (Nat.eq_dec (val xs (outside h k)) 0) as [eq|ne];[assumption|].
  pose proof (@MarkerRepair.cheaper h k xs ne).
  unfold vlevel_imax_nat in high. destruct (val xs (outside h k));lia.
Qed.

Print Assumptions formed_bonus.
Print Assumptions value.
Print Assumptions sample.
Print Assumptions outer_scoped.
Print Assumptions inner_scoped.
Print Assumptions outer_hit.
Print Assumptions inner_hit.
