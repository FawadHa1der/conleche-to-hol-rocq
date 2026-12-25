(** The outside line is free but above the low cut. Only marker
    supports can then matter at that cut. Reuse their winning probes
    at the high cut when the marker point is cheap. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount SupportWeight
  WinnerPeak WinnerErase WinnerFocus WinnerWorld WinnerCount WinnerLower WindowCount
  WindowGuard WindowWorld BlindRowMachine BothTotal MarkerWorld PeakCuts
  SignalRoute SignalRouteFast SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require GuardLimit GuardSignal FilterHeavy FilterTotal FilterLight PeakMachine
  DepthSmall DepthFloor DepthTotal EscapePack EscapeLock.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.
From Joint Require Import WinnerHeight.
From Joint Require FlatUpper FlatCost FlatZero RangeTotal SignalCap.

From Joint Require Import JointDeepBounds.

From Joint Require Import FlatList.
From Joint Require FlatFixed FlatPrice SignalExact PeakStatic JointFlat.

Local Abbreviation answer := PeakStatic.answer.
From Joint Require Import FilterHit JointFlatList.
From Joint Require GuardRank GuardCover GuardFocus MarkerCount MarkerSplit
  PeakSpectrum FilterReuse JointDeepRows.

From Joint Require FilterBudget PeakBatch.
From Joint Require PeakStep PeakInterpolate PeakCount FilterCount WinnerLower DeepRoster.
Local Abbreviation bcut h := (S (width h 1)).
Local Abbreviation ccut h := (S (bcut h)).
Local Abbreviation point := GuardLimit.point.
Local Abbreviation amount h := (MarkerSplit.charge h 1).
Local Abbreviation lo h z := (GuardCover.readout h 1 (false,z)).
Local Abbreviation hi h z := (PeakBatch.ask h 1 (false,z)).
From Joint Require Import OneUpperCore.
From Joint Require TripleAsk TripleRow TriplePack DepthRay DepthRows WindowExact WindowExactCount.

Lemma outside h w i : In (true,(w,i)) (MarkerCount.tickets h 1) ->
  0<nth (h+0) (TripleRow.row (h+1) (true,(w,i))) 0.
Proof.
  intro mem. apply PeakStep.inside in mem. apply PeakCount.member in mem as [len [live _]].
  assert (enabled:In (h+0) (positions w)).
  { unfold PeakCount.live in live.
    destruct w as [|a [|[|] w]];cbn [length] in len;unfold width in len;try lia;try contradiction.
    cbn [positions]. destruct a;cbn [In];intuition lia. }
  pose proof (proj1 (SupportWeight.sizes w)).
  unfold TripleRow.row,GuardFocus.probe. cbn [fst snd]. rewrite app_nil_r,TripleRow.coord.
  unfold width in len. destruct (in_dec Nat.eq_dec (h+0) (positions w));[destruct (h+0=?i);lia|contradiction].
Qed.

Lemma full_cost h i u : val (point h) u<=val (lo h (repeat true h,i)) u.
Proof.
  apply GuardLimit.monotone,GuardLimit.least.
  pose proof (proj1 (@WinnerFocus.program (repeat true h) i (bcut h - weight (repeat true h))
     ltac:(rewrite SupportLadder.full;unfold width;lia) [])) as mask.
  now rewrite repeat_length in mask.
Qed.

Lemma reduce_wins h u : bcut h<val (axis (h+0)) u -> bcut h<val (point h) u ->
  (TripleAsk.wins (h+1) (MarkerCount.tickets h 1) u <-> pure h u).
Proof.
  intros costly dear. split.
  - intros ([b [w i]] & mem & win). destruct b.
    + pose proof (@GuardLimit.monotone u _ _ (@axis_le _ _ (@outside h w i mem))).
      unfold width in costly. lia.
    + exists (w,i). split;[|exact win].
      apply MarkerCount.listed in mem. apply WinnerLower.label in mem.
      unfold pool. rewrite found,lengths. tauto.
  - intros ([w i] & mem & win).
    exists (false,(w,i)). split;[|exact win].
    apply MarkerCount.listed,WinnerLower.label. unfold pool in mem.
    rewrite found,lengths in mem. split;[tauto|]. split;[|tauto].
    intro all. subst w. exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ dear (Nat.le_trans _ _ _ (full_cost h i u) win))).
Qed.

Lemma outside_route h q u :
  vlevel_wf (width h 1) u -> DepthRay.safe h 1 q u ->
  bcut h<val (line h 1 0 q) u -> val (line h 1 0 q) u<q ->
  q<=val (line h 1 1 q) u ->
  (total h 1 u <-> val [] u=0 /\
    ((val (point h) u<=bcut h /\ val (line h 1 0 q) u<=ccut h) \/ pure h u)).
Proof.
  intros wf safe high low blocked.
  destruct (@DepthRay.free h 1 0 q u low) as [free eq].
  rewrite side_base in eq by lia. rewrite eq in high.
  assert (route_:routes h 1 u) by (exists 0;auto).
  rewrite (@DepthRay.reduce h 1 u wf route_),eq. apply and_iff_compat_l.
  destruct (Nat.leb_spec (val (point h) u) (bcut h)) as [cheap|dear].
  - destruct (le_dec (val (axis (h+0)) u) (ccut h)) as [ok|bad].
    + split;[auto|intro]. apply (@route_hit h 1 u _ 0 free). now rewrite side_base by lia.
    + assert (notop:~route h 1 1 u).
      { rewrite <-(@DepthRay.price h 1 1 q u ltac:(lia) safe). lia. }
      rewrite (@OneUpperCore.high h u cheap ltac:(lia) notop). intuition lia.
  - rewrite (@reduce_wins h u high dear). intuition lia.
Qed.

Lemma room h : 0<h -> h*2^(h-1)+2<=amount h.
Proof.
  intro pos. assert (enough:h+1<=2^h).
  { induction pos;[cbn;lia|]. rewrite Nat.pow_succ_r by lia. lia. }
  pose proof (MarkerSplit.marker_cost h).
  unfold MarkerSplit.charge,WindowExactCount.charge,WindowExact.choices.
  change (2^1-1) with 1. nia.
Qed.

Print Assumptions outside.
Print Assumptions full_cost.
Print Assumptions reduce_wins.
Print Assumptions outside_route.
Print Assumptions room.
