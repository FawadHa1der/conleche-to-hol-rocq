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
Local Unset Lia Cache.
From Joint Require PeakMachine DeepLower DepthFloor OutsideLatch.
From Joint Require Import FlatList.

(** At any exterior ordinary ticket, force an observation below the
    high-winner threshold. The two inputs coincide at every other
    support, including every strict superset of the selected mask. *)
Section Demand.
Variables (h k:nat) (w:word) (i:nat).
Local Abbreviation d := (width h k).
Local Abbreviation b := (bcut h k).
Local Abbreviation c := (ccut h k).
Local Abbreviation raw := (MarkerWorld.outer h k w i).
Local Abbreviation wall := (MarkerWorld.base h k).
Local Abbreviation out := (MarkerWorld.out h k).
Definition sample raised :=
  VLMax raw (VLIMax (OutsideLatch.latch w c raised) (outside h k)).

Hypothesis len:length w=d.
Lemma formed raised : vlevel_wf d (sample raised).
Proof.
  split;[exact (proj1 (proj2 (MarkerWorld.formed_all h k w i)))|].
  split;[apply OutsideLatch.scoped;lia|apply outside_wf;unfold width;lia].
Qed.
Lemma room raised : depth (sample raised)<=c.
Proof.
  assert (old:depth raw=c) by exact (DepthFloor.repaired h k (true,(w,i))).
  pose proof (OutsideLatch.bound w c raised). unfold sample. cbn [depth]. rewrite outer0. lia.
Qed.
Lemma allowed raised : GuardRay.allowed h k (sample raised).
Proof.
  split;[apply formed|]. intro. unfold GuardRay.light.
  set (xs:=GuardSignal.ray h k (S (GuardRay.cut h k))).
  assert (off:val xs (outside h k)=0).
  { apply GuardSignal.outside_zero. intros j span. unfold xs. rewrite GuardSignal.blocks.
    destruct (Nat.ltb_spec j h),(Nat.eqb_spec j (h+k));lia. }
  unfold sample. cbn [vlevel_eval]. rewrite off. cbn [vlevel_imax_nat].
  rewrite Nat.max_0_r. eapply Nat.le_trans;[apply MarkerWorld.gap_outer|apply GuardSignal.ray_cap].
Qed.

Lemma live xs : val xs (outside h k)<>0 ->
  S (val xs (peak d)+weight (code d xs))<=S (val xs raw).
Proof.
  intro active. pose proof (@outside_le h k d xs ltac:(unfold width;lia)).
  pose proof (@MarkerRepair.one_unit d w i xs).
  rewrite payment in H0 by lia.
  unfold MarkerWorld.outer,WindowWorld.change,wrap. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct (val xs (outside h k));lia.
Qed.

Lemma observe xs : code d xs=w ->
  val xs (sample false)=val xs raw /\
  (val xs (outside h k)<>0 -> c<=val xs (sample true)).
Proof.
  intro mask. pose proof (OutsideLatch.read w c xs) as r. rewrite len in r.
  destruct r as [_ [_ [same _]]]. destruct (same mask) as [on high].
  unfold sample. cbn [vlevel_eval]. rewrite on,high.
  pose proof (@outside_le h k d xs ltac:(unfold width;lia)). pose proof (@live xs).
  unfold vlevel_imax_nat. destruct (val xs (outside h k));intuition lia.
Qed.

Lemma paid xs : leap raw out b xs ->
  code d xs=w /\ val xs (outside h k)<>0.
Proof.
  intros [small high].
  assert (diff:MarkerModel.sees h k (true,(w,i)) xs).
  { intro eq. apply (@MarkerWorld.misses h k xs).
    split;[now rewrite <-eq|assumption]. }
  split;[exact (proj1 (MarkerModel.exterior diff))|].
  intro off. apply diff. unfold MarkerModel.variant,MarkerWorld.outer,MarkerWorld.base.
  cbn [vlevel_eval].
  now rewrite (@MarkerRepair.quiet h k w i xs off).
Qed.

Lemma refuses : ~PeakMachine.total h k (sample true).
Proof.
  unfold PeakMachine.total. rewrite <-(GuardRay.equivalent (allowed true)),(@GuardRank.reach h k _ (formed true)).
  intros [_ (xs & small & high)].
  assert (lo:val xs raw<=b) by (unfold sample in small;cbn [vlevel_eval] in small;lia).
  destruct (@paid xs (conj lo high)) as [mask on].
  pose proof (proj2 (@observe xs mask) on). lia.
Qed.
Lemma accepts : 0<h -> In (w,i) (WindowExactCount.labels h k) ->
  PeakMachine.total h k (sample false).
Proof.
  intros pos tag. unfold PeakMachine.total.
  rewrite <-(GuardRay.equivalent (allowed false)),(@GuardRank.reach h k _ (formed false)). split.
  - assert (off:val [] (outside h k)=0) by (apply MarkerRepair.short;cbn;lia).
    pose proof (@MarkerWorld.low h k pos). pose proof (MarkerWorld.gap_outer h k w i []).
    unfold sample. cbn [vlevel_eval]. rewrite off. cbn [vlevel_imax_nat]. lia.
  - destruct (@MarkerRepair.repair_outer h k w i tag) as [xs witness]. exists xs.
    destruct (@paid xs witness) as [mask on]. unfold leap in *.
    rewrite (proj1 (@observe xs mask)). assumption.
Qed.

Theorem separates xs : val xs (sample false)<>val xs (sample true) ->
  code d xs=w /\ val xs (peak d)+weight w<=b.
Proof.
  intro diff. assert (on:val xs (outside h k)<>0).
  { intro off. apply diff. unfold sample. cbn [vlevel_eval]. now rewrite off. }
  pose proof (OutsideLatch.read w c xs) as r. rewrite len in r.
  destruct r as [_ [_ [same other]]].
  assert (mask:code d xs=w).
  { destruct (list_eq_dec Bool.bool_dec (code d xs) w) as [yes|no];[assumption|].
    exfalso. apply diff. unfold sample. cbn [vlevel_eval]. now rewrite (other no). }
  split;[assumption|]. destruct (same mask) as [lo hi].
  pose proof (@live xs on) as charge. rewrite mask in charge.
  unfold sample in diff. cbn [vlevel_eval] in diff. rewrite lo,hi in diff.
  unfold vlevel_imax_nat in diff. destruct (val xs (outside h k));lia.
Qed.
End Demand.

Theorem required h k D qs read w i : 0<h -> S (S (width h k))<=D ->
  works h k D qs read -> In (w,i) (WindowExactCount.labels h k) ->
  exists xs,In xs qs /\ code (width h k) xs=w /\
    val xs (peak (width h k))+weight w<=S (width h k).
Proof.
  intros pos deep ok tag. pose proof (proj1 (WindowExactCount.listed _ _ _ _) tag) as [len _].
  destruct (@DeepLower.distinguish h k D qs read _ _ ok
    (@formed h k w i len false) (@formed h k w i len true)
    (Nat.le_trans _ _ _ (@room h k w i len false) deep)
    (Nat.le_trans _ _ _ (@room h k w i len true) deep)
    (@accepts h k w i len pos tag) (@refuses h k w i len))
    as [xs [mem diff]]. exists xs. split;[assumption|]. exact (@separates h k w i len xs diff).
Qed.

Print Assumptions formed.
Print Assumptions room.
Print Assumptions allowed.
Print Assumptions live.
Print Assumptions observe.
Print Assumptions paid.
Print Assumptions refuses.
Print Assumptions accepts.
Print Assumptions separates.
Print Assumptions required.
