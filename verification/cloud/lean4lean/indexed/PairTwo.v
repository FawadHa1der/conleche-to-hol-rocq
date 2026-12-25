(** The first batch prices every delayed ray. A costly free outside
    ray is enough to filter the second list before learning even
    the marker price. For h>=2 the resulting savings cover all binary
    support queries and both fixed probes. *)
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
From Joint Require Import PairTwoLists.
From Joint Require Phases PairTwoRows PairTwoBudget PairTwoPay.

Definition outside h k j y : batch :=
  (PairTwoRows.rows h k j,
    fun rs=>PairTwoPay.test h k j y (DeepRoster.lookup (PairTwoRows.rows h k j) rs)).
Definition choose h k q (f:nat->nat) :=
  if f k<?q then
    if f k<=?bcut h k then origin else marked h k q f
  else match DepthGather.first k q f with
    | None=>bare h k
    | Some j=>if f j<=?bcut h k then origin else outside h k j (f j)
    end.

Lemma shape h k q f : 2<=h -> 0<k -> ccut h k<=q -> fits h k q (choose h k q f).
Proof.
  intros many live cap. unfold choose. destruct (f k<?q).
  - destruct (f k<=?bcut h k);[apply origin_fit|apply marked_fit];lia.
  - destruct (DepthGather.first k q f) as [j|] eqn:pick;[|apply bare_fit;lia].
    destruct (f j<=?bcut h k);[apply origin_fit;lia|].
    unfold DepthGather.first in pick. apply find_some in pick as [mem _]. apply in_seq in mem.
    assert (lt:j<k) by lia. unfold fits,outside. cbn [fst]. split.
    + rewrite (@PairTwoRows.size h k j lt). pose proof (@PairTwoBudget.room h k j many lt). lia.
    + now apply PairTwoRows.height.
Qed.

Theorem decode h k q u f : 0<h -> vlevel_wf (width h k) u ->
  DepthRay.safe h k q u -> bcut h k<q ->
  (forall j,j<=k -> f j=val (line h k j q) u) ->
  (result (choose h k q f) u=true <-> total h k u).
Proof.
  intros pos wf safe cap seen. unfold choose.
  assert (side_:DepthRows.known h k q u f) by (intros j lt;apply seen;lia).
  destruct (Nat.ltb_spec (f k) q) as [free|blocked].
  - rewrite seen in free by lia.
    destruct (Nat.leb_spec (f k) (bcut h k)) as [ok|heavy].
    + rewrite origin_read. symmetry. apply (@cheap h k q u k wf cap ltac:(lia)).
      now rewrite <-seen.
    + destruct (@DepthRay.free h k k q u free) as [route_ eq]. rewrite top_base in eq.
      assert (path:routes h k u) by (exists k;auto).
      rewrite (@DepthRay.reduce h k u wf path). rewrite seen in heavy by lia.
      assert (cost:bcut h k<val (point h) u) by lia.
      rewrite (proj2 (Nat.leb_gt _ _) cost).
      apply marked_read;[assumption|unfold width in cap;lia|assumption].
  - rewrite seen in blocked by lia.
    destruct (DepthGather.first k q f) as [j|] eqn:pick.
    + destruct (@DepthGather.picked h k q u f j side_ pick) as (lt & free & eq).
      destruct (Nat.leb_spec (f j) (bcut h k)) as [ok|heavy].
      * rewrite origin_read. symmetry. apply (@cheap h k q u j wf cap ltac:(lia)).
        rewrite <-seen by lia. exact ok.
      * rewrite side_base in eq by assumption. rewrite eq in heavy |- *.
        apply (@PairTwoPay.read h k j u _ wf (@DeepRoster.replay (PairTwoRows.rows h k j) u) lt free);[|exact heavy].
        intro found. apply (proj2 (@DepthRay.price h k k q u ltac:(lia) safe)) in found. lia.
    + rewrite bare_read. symmetry. apply DepthRay.none;[assumption|].
      exact (@DepthGather.missed h k q u f safe side_ pick blocked).
Qed.

Definition first h k q := map (fun i=>line h k i q) (seq 0 (S k)).
Definition price (rs:list nat) j := nth j rs 0.

Lemma prices h k q u j : j<=k -> price (answer (first h k q) u) j=val (line h k j q) u.
Proof.
  intro le. unfold price,answer,first. rewrite map_map.
  set (f:=fun i=>val (line h k i q) u).
  assert (lt:j<length (map f (seq 0 (S k)))) by (rewrite length_map,length_seq;lia).
  rewrite (nth_indep _ _ (f 0) lt),map_nth,seq_nth by lia. reflexivity.
Qed.

Theorem upper h k D : 2<=h -> 0<k -> S (width h k)<=D ->
  Phases.two h k D (amt h k+2) (S (S D)).
Proof.
  intros many live deep. set (q:=S (S D)).
  exists (first h k q),(fun rs=>fst (choose h k q (price rs))),
    (fun rs=>snd (choose h k q (price rs))).
  split.
  - apply Forall_forall. intros x m. apply in_map_iff in m as [j [<- _]]. apply line_ok;unfold q;lia.
  - split.
    + intro rs. unfold first. rewrite length_map,length_seq.
      apply shape;unfold q;lia.
    + intros u wf dep.
      assert (safe:DepthRay.safe h k q u).
      { replace q with (DepthRay.height h k D) by (unfold q,DepthRay.height;lia).
        now apply DepthRay.ceiling. }
      exact (@decode h k q u _ ltac:(lia) wf safe ltac:(unfold q;lia) (@prices h k q u)).
Qed.

Print Assumptions shape.
Print Assumptions decode.
Print Assumptions prices.
Print Assumptions upper.
