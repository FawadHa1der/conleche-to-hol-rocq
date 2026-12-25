(** A costly free outside coordinate rules out an entire half
    of the supports for the low test. Ask for one binary point
    on each surviving support and one winner per retained ticket. *)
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

From Joint Require FilterBudget PeakBatch DeepRoster.
From Joint Require MenuMasks TripleRow TwinProbe PeakCount FilterCount WindowExactCount.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (bcut h k)).
Local Abbreviation point := GuardLimit.point.
Local Abbreviation low := GuardCover.readout.
Local Abbreviation high := PeakBatch.ask.
From Joint Require Import AtlasRows.
From Joint Require CensusEscape.
From Joint Require TripleAsk TriplePack DepthGather DepthRows DepthRay PeakStep AtlasPay.
Local Abbreviation short := FilterBudget.short.
Local Abbreviation amt := MarkerSplit.charge.

Definition absent h k j :=
  filter (fun w=>negb (FilterCount.present (h+j) w)) (words (width h k)).
Definition probe h k (t:MarkerCount.tag) :=
  if fst t then high h k t else low h k t.
Definition rows h k j :=
  []::point h::map binary (absent h k j) ++ map (probe h k) (short h k j).

Lemma size h k j : j<k ->
  length (rows h k j)=2+2^(h+k)+length (short h k j).
Proof.
  intro lt. unfold rows,absent. cbn [length]. rewrite length_app,!length_map.
  pose proof (filter_length (FilterCount.present (h+j)) (words (width h k))) as part.
  pose proof (proj1 (@FilterCount.count (h+k) (h+j) ltac:(lia))) as half.
  unfold FilterCount.masks in half. unfold width in *. rewrite SparseQueries.count in part.
  rewrite Nat.pow_succ_r in part by lia. lia.
Qed.

Lemma height h k j q : ccut h k<=q -> bounded q (rows h k j).
Proof.
  intro cap. unfold rows. constructor;[constructor|].
  constructor;[rewrite GuardLimit.point_eq;apply repeat_ok;lia|].
  apply Forall_app. split;apply Forall_forall;intros x m;apply in_map_iff in m as [t [<- _]].
  - unfold binary. apply JointDeepRows.focus_ok;lia.
  - unfold probe,GuardCover.readout,PeakBatch.ask,GuardFocus.probe.
    destruct (fst t);rewrite app_nil_r;apply JointDeepRows.focus_ok;lia.
Qed.

Lemma omitted h k j w i :
  In (true,(w,i)) (short h k j) -> In (binary w) (rows h k j).
Proof.
  intro m. apply filter_In in m as [m keep]. apply PeakCount.member in m as [len _].
  right;right. apply in_or_app. left. apply in_map. unfold absent.
  apply filter_In. split;[now apply lengths|exact keep].
Qed.

Lemma recorded h k j t : In t (short h k j) -> In (probe h k t) (rows h k j).
Proof. intro m. right;right. apply in_or_app;right;now apply in_map. Qed.

Lemma removed h k j u t :
  bcut h k<val (axis (h+j)) u -> In t (MarkerCount.tickets h k) ->
  val (low h k t) u<=bcut h k -> In t (short h k j).
Proof.
  intros costly tag cheap. apply PeakStep.inside in tag. apply filter_In. split;[exact tag|].
  destruct t as [[|] [w i]];[|reflexivity].
  unfold FilterBudget.keep. cbn [fst snd andb].
  destruct (FilterCount.present (h+j) w) eqn:on;[|reflexivity].
  apply FilterCount.here in on. apply PeakCount.member in tag as [len _].
  assert (bit:0<nth (h+j) (low h k (true,(w,i))) 0).
  { unfold GuardCover.readout,GuardFocus.probe. cbn [fst snd]. rewrite app_nil_r,TripleRow.coord.
    pose proof (proj1 (SupportWeight.sizes w)).
    destruct (in_dec Nat.eq_dec (h+j) (positions w));[destruct (h+j=?i);lia|contradiction]. }
  pose proof (@GuardLimit.monotone u _ _ (@axis_le _ _ bit)). exfalso. lia.
Qed.

Print Assumptions size.
Print Assumptions height.
Print Assumptions omitted.
Print Assumptions recorded.
Print Assumptions removed.
