(** Just below the last-cut threshold, a single constant row forces a
    hit for every hidden level. The full outer price needs height two.
    With an empty outside window only the inner price is available, so
    use height three and one less successor in the hidden level. *)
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

From Joint Require RidgeRank RidgeHigh.

Definition height k := if k=?0 then 3 else 2.
Definition row h k := repeat (height k) (width h k).

Lemma entry h k i : i<width h k -> nth i (row h k) 0=height k.
Proof.
  intro lt. unfold row. assert (b : i<length (repeat (height k) (width h k)))
    by now rewrite repeat_length.
  rewrite (nth_indep _ _ (height k) b). apply nth_repeat.
Qed.

Lemma full_price h k d : 0<d -> d<=width h k ->
  S (height k+d)<=val (row h k) (reference d).
Proof.
  intros pos len. assert (on:0<height k) by (unfold height;destruct (k=?0);lia).
  assert (all:code d (row h k)=repeat true d).
  { apply GuardLimit.full. intros i lt. rewrite entry by lia. assumption. }
  pose proof (@SignalRoute.peak_lower d (row h k) 0 pos) as low.
  rewrite entry in low by lia. rewrite payment,all,SupportLadder.full by lia. lia.
Qed.

Lemma bright h k : 0<h -> ccut h k<val (row h k) (out h k).
Proof.
  intro pos. destruct (Nat.eq_dec k 0) as [->|nz].
  - pose proof (@full_price h 0 h pos ltac:(unfold width;lia)) as low.
    unfold out. cbn [vlevel_eval]. unfold width,height in *. cbn [Nat.eqb] in *. lia.
  - pose proof (@full_price h k (width h k) ltac:(unfold width;lia) (le_n _)) as low.
    pose proof (@SignalRoute.outer_lower h k (row h k) 0 ltac:(lia)) as live.
    rewrite entry in live by (unfold width;lia).
    unfold height in low,live. rewrite (proj2 (Nat.eqb_neq k 0) nz) in low,live.
    unfold out,WindowWorld.out,WindowWorld.base,wrap. cbn [vlevel_eval].
    unfold vlevel_imax_nat. destruct (val (row h k) (outside h k));lia.
Qed.

Theorem automatic h k u : 0<h -> vlevel_wf (width h k) u ->
  depth u<RidgeHigh.threshold h k -> leap u (out h k) (ccut h k) (row h k).
Proof.
  intros pos wf small. split;[|apply bright;assumption].
  pose proof (@SignalRoute.upper (width h k) u (row h k) (height k) wf
    (fun i lt => Nat.eq_le_incl _ _ (@entry h k i lt))) as bound.
  unfold RidgeHigh.threshold in small. unfold height in bound. destruct (k=?0);lia.
Qed.

Lemma stable h k r u : ccut h k<r -> vlevel_wf (width h k) u ->
  (at_number (env (h+k) u (out h k)) r <-> top h k u).
Proof.
  intros later wf. unfold top. rewrite !(@PeakSpectrum.spectrum h k u wf).
  split;intros [z | [off [lo hi]]];try lia;
    (right;split;[exact off|split;[intro;apply lo;lia|intro;apply hi;lia]]).
Qed.

Theorem easy h k D u : 0<h -> D<RidgeHigh.threshold h k ->
  vlevel_wf (width h k) u -> depth u<=D ->
  (top h k u <-> at_number (env (h+k) u (out h k)) 1).
Proof.
  intros pos small wf cap.
  assert (last:hit h k u (ccut h k)).
  { exists (row h k). apply automatic;[assumption|assumption|lia]. }
  assert (low:D<bcut h k) by (unfold RidgeHigh.threshold in small;destruct (k=?0);lia).
  rewrite (@top_iff h k u wf). unfold GuardRank.rank.
  rewrite (@RidgeRank.easy h k D (ccut h k) u (le_n _) (or_introl low) wf cap),
    (@RidgeRank.easy h k D 1 u ltac:(lia) (or_introl low) wf cap). intuition lia.
Qed.

Print Assumptions entry.
Print Assumptions full_price.
Print Assumptions bright.
Print Assumptions automatic.
Print Assumptions stable.
Print Assumptions easy.

