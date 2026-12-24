(** Every ticket changes the decision at its own query. *)
(** The complete numerical spectrum has only four shapes. Escape
    remains a separate condition even when all numerical ranks hold. *)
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
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise
  GuardSignal GuardRank GuardRay GuardOrigin GuardRaised GuardBlock GuardFocus GuardMachine.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (S (width h k))).
From Joint Require Import PeakCuts.

From Joint Require PeakCount PeakSpectrum.

From Joint Require PeakBatch.

From Joint Require Import PeakEdit.

Lemma paid d c w i : S d<c -> length w=d -> In i (positions w) ->
  let xs:=GuardFocus.probe c w i in
  length xs=d /\ code d xs=w /\ val xs (reference d)=S c /\
  val xs (edit d w i)<=c /\ val xs (peak d)<=c.
Proof.
  intros wide len hit. cbv zeta. unfold GuardFocus.probe.
  pose proof (proj1 (SupportWeight.sizes w)) as le.
  assert (big : 1<c-weight w) by lia.
  set (xs := focus w i (c-weight w) ++ []).
  destruct (WinnerFocus.program w i big []) as [mask [low [_ win]]].
  specialize (win hit). fold xs in mask,low,win. rewrite len in mask,low,win.
  assert (value : val xs (reference d)=S c) by (rewrite payment by lia;rewrite mask,win;lia).
  assert (discount : val xs (edit d w i) <> val xs (reference d)).
  { apply changed_iff. split;[exact mask|lia]. }
  pose proof (WinnerErase.falls d w i xs).
  split;[unfold xs;rewrite length_app,WinnerFocus.width,len;cbn;lia|].
  repeat split;auto;lia.
Qed.

Theorem repair h k t : In t (PeakCount.tickets h k) ->
  leap (change h k t) (out h k) (ccut h k) (PeakBatch.ask h k t).
Proof.
  destruct t as [[] [w i]];intro mem;apply PeakCount.member in mem;
    set (xs:=GuardFocus.probe (ccut h k) w i);
    pose proof (WindowGuard.cap h xs (VLParam (h+k))) as cap;cbn [vlevel_eval] in cap.
  - destruct mem as [len [live hit]].
    destruct (@paid (width h k) (ccut h k) w i ltac:(lia) len hit)
      as [size [mask [full [cheap top]]]].
    fold xs in mask,full,cheap,top.
    assert (on : val xs (outside h k)<>0).
    { intro off. apply live. rewrite <-mask. apply (proj2 (proj2 (masks h k xs))),off. }
    pose proof (@MarkerRepair.cheaper h k xs on).
    pose proof (@outside_le h k (width h k) xs ltac:(unfold width;lia)).
    pose proof (@peak_le h (width h k) xs ltac:(unfold width;lia)).
    assert (sig : nth (h+k) xs 0<=ccut h k).
    { cbn [width peak vlevel_eval] in top. lia. }
    unfold PeakBatch.ask. cbn [fst snd]. fold xs. unfold leap,change,wire,out,WindowWorld.out,WindowWorld.base,wrap.
    cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (val xs (outside h k));split;lia.
  - destruct mem as [len hit].
    destruct (@paid h (ccut h k) w i ltac:(unfold width;lia) len hit)
      as [size [mask [full [cheap top]]]].
    fold xs in size,mask,full,cheap,top.
    rewrite nth_overflow in cap by lia.
    unfold PeakBatch.ask. cbn [fst snd]. fold xs. unfold leap,change,wire,out. cbn [vlevel_eval].
    rewrite (@MarkerRepair.short h k xs ltac:(lia)). cbn [vlevel_imax_nat]. split;lia.
Qed.

Print Assumptions paid.
Print Assumptions repair.
