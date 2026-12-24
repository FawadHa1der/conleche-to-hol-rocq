(** Keep the width and the depth promise fixed. Moving just the last
    marked coordinate outside changes which of the two exact decision
    problems costs more. Both ratios are unbounded along the same family. *)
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

From Joint Require PeakPack PeakRepair.

From Joint Require PeakLower SignalRouteFast.

From Joint Require PeakMachine.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.
From Joint Require DepthFloor DepthTotal.

From Joint Require Import RidgeGate.

From Joint Require Import RidgeWorld.

From Joint Require Import RidgeWitness.

From Joint Require RidgeLower.

From Joint Require DepthSmall FilterLight RidgeTotal.

From Joint Require RidgeRank RidgeHigh RangeRank FlatZero FlatCost FlatFixed.

From Joint Require RangeTotal FlatPrice.

Lemma all_inside h : 0<h -> PeakCount.price h 0=h*2^(h-1).
Proof.
  intro pos. pose proof (@PeakCount.deficit h 0 pos) as eq.
  unfold width in eq. rewrite Nat.add_0_r in eq. replace (S h-1) with h in eq by lia.
  assert (p:2^h=2*2^(h-1)) by (destruct h;[lia|replace (S h-1) with h by lia;reflexivity]).
  rewrite p in eq. nia.
Qed.

Lemma total_here h k :
  RangeTotal.cost h k (width h k)=FlatCost.cost h k.
Proof. unfold RangeTotal.cost. rewrite Nat.leb_refl,orb_true_r. reflexivity. Qed.

Lemma inside h : 0<h ->
  RangeRank.high_cost h 0 (S h)=h*2^(h-1)+2 /\
  RangeTotal.cost h 0 (S h)=S h.
Proof.
  intro pos. replace (S h) with (width h 0) by (unfold width;lia).
  rewrite total_here. unfold RangeRank.high_cost,RidgeHigh.threshold,PeakLower.cost,FlatCost.cost.
  rewrite (all_inside pos). change (0=?0) with true. rewrite Nat.leb_refl.
  change (0<?0) with false. rewrite andb_false_r. unfold width. split;lia.
Qed.

Lemma outside h : 1<h ->
  RangeRank.high_cost h 1 (S (S h))=1 /\
  RangeTotal.cost h 1 (S (S h))=S (S (S h)).
Proof.
  intro pos. replace (S (S h)) with (width h 1) by (unfold width;lia).
  rewrite total_here. unfold RangeRank.high_cost,RidgeHigh.threshold,FlatCost.cost.
  change (1=?0) with false. cbn -[width Nat.leb Nat.ltb PeakLower.cost]. rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)).
  rewrite (proj2 (Nat.ltb_lt _ _) pos). change (0<?1) with true.
  split;[reflexivity|]. unfold width. cbn [andb]. lia.
Qed.

Lemma exponential n : n+1<=2^n.
Proof. induction n as [|n ih];[reflexivity|]. rewrite Nat.pow_succ_r by lia. lia. Qed.

Theorem reversal m h : 1<h -> 2*m<=h ->
  let d:=S (S h) in
  width (S h) 0=d /\ width h 1=d /\
  m*RangeTotal.cost (S h) 0 d<RangeRank.high_cost (S h) 0 d /\
  m*RangeRank.high_cost h 1 d<RangeTotal.cost h 1 d.
Proof.
  intros big enough d. unfold d.
  destruct (@inside (S h) ltac:(lia)) as [ni ti]. destruct (outside big) as [no to_].
  rewrite ni,ti,no,to_. replace (S h-1) with h by lia. pose proof (exponential h). unfold width. repeat split;nia.
Qed.

Print Assumptions all_inside.
Print Assumptions total_here.
Print Assumptions inside.
Print Assumptions outside.
Print Assumptions exponential.
Print Assumptions reversal.
