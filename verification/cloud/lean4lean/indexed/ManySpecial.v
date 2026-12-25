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
From Joint Require Import SignalRoute FlatList.
From Joint Require SignalRouteGame PeakEdit PeakPack PeakRepair PeakBatch PeakCount PeakMachine
  FilterHit DeepLower DeepPoint DepthFloor OutsideLow.
From Joint Require OutsideHigh FilterBudget FilterCount DepthTotal.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation short := FilterBudget.short.

From Joint Require PairForce PairForceCount TripleRow TripleShape SidePack SideWeight.
From Joint Require ManyWorld.
Import ManyWorld.
From Joint Require ManyTags ManyClass.
(** At the lower cut a live marker is already fatal when the floor
    is c. Without a marker the output can exceed b only by the raw
    exterior price. A crossing therefore identifies the exact edit,
    whose support determines the remaining active floors. *)
Section Fixed.
Variables (k j l:nat).
Hypotheses (jl:j<k) (ll:l<k) (ne:j<>l).
Local Abbreviation d := (width 1 k).
Local Abbreviation b := (bcut 1 k).
Local Abbreviation c := (ccut 1 k).
Local Abbreviation Y := (1+j).
Local Abbreviation Z := (1+l).
Local Abbreviation T := (1+k).
Local Abbreviation guard := (other T Y).
Local Abbreviation paint := (coat k j l).
Local Abbreviation ref := (PeakEdit.ref 1 k).
Local Abbreviation cut := (PeakEdit.change 1 k).
Local Abbreviation out := (MarkerWorld.out 1 k).
Local Abbreviation good u := (vlevel_wf d u /\ depth u<=c /\ total 1 k u).
Local Abbreviation bad u := (vlevel_wf d u /\ depth u<=c /\ ~total 1 k u).

Lemma exterior x : nth 0 x 0=0 -> b<val x out ->
  val x (outside 1 k)<>0 /\ b<val x ref.
Proof.
  intros off loud.
  assert (miss:code 1 x<>repeat true 1).
  { intro all. pose proof (proj1 (GuardLimit.full _ _) all 0 ltac:(lia)). lia. }
  rewrite (@PeakCuts.part 1 k x miss) in loud.
  split.
  - intro quiet. unfold GuardDrop.drop,reference in loud.
    cbn [vlevel_eval peak] in loud. rewrite quiet,off in loud.
    cbn [vlevel_imax_nat Nat.max] in loud. lia.
  - unfold PeakEdit.ref. cbn [vlevel_eval]. lia.
Qed.

Lemma active x : nth Y x 0=0 -> val x (outside 1 k)<>0 -> 0<val x guard.
Proof.
  intros absent on. pose proof (@outside_le 1 k T x ltac:(lia)).
  pose proof (proj2 (proj2 (bounds T Y x))) as max.
  destruct (lt_dec (val x guard) (val x (peak T))) as [lt|le];[specialize (max lt)|];lia.
Qed.

Lemma charged z p t x :
  leap (paint c z p (cut t)) out b x ->
  PeakPack.seen 1 k t x /\ nth 0 x 0=0 /\
    (0<nth Z x 0 -> z<=b /\ (0<nth T x 0 -> p<=b)).
Proof.
  intros [lo hi]. unfold coat in lo. cbn [vlevel_eval] in lo.
  rewrite !strat_numeral_eval in lo.
  assert (off:nth 0 x 0=0).
  { unfold vlevel_imax_nat in lo. destruct (nth 0 x 0);lia. }
  destruct (@exterior x off hi) as [on ref_hi].
  split.
  - assert (cost:val x (core k j (cut t))<=b) by lia.
    unfold core in cost. cbn [vlevel_eval] in cost. rewrite DeepPoint.raised in cost.
    cbn [vlevel_eval] in cost. unfold vlevel_imax_nat in cost.
    assert (absent:nth Y x 0=0) by (destruct (nth Y x 0);lia).
    pose proof (@active x absent on).
    intro eq. rewrite eq in cost. destruct (val x guard);lia.
  - split;[assumption|]. unfold vlevel_imax_nat in lo.
    destruct (nth Z x 0),(nth T x 0);intuition lia.
Qed.

Lemma reject z p t : z<=c -> p<=c ->
  (forall x,PeakPack.seen 1 k t x -> nth 0 x 0=0 ->
    (0<nth Z x 0 -> z<=b /\ (0<nth T x 0 -> p<=b)) -> False) ->
  bad (paint c z p (cut t)).
Proof.
  intros zc pc impossible.
  pose proof (@ManyClass.formed k j l jl ll ne c z p (cut t) (proj2 (PeakEdit.formed 1 k t))) as wf.
  split;[exact wf|]. split.
  - exact (@ManyClass.height k j l jl ll ne c z p (cut t) (le_n _) zc pc
      (@ManyClass.edit_depth k j l jl ll ne t)).
  - intro yes. apply (@FilterHit.classify 1 k _ wf) in yes.
    destruct yes as [_ [[x crosses] _]].
    destruct (@charged z p t x crosses) as [seen [off costs]].
    exact (impossible x seen off costs).
Qed.

Lemma peak_paid t x : val x (outside 1 k)<>0 ->
  val x (peak T)<=val x (cut t).
Proof.
  intro on. pose proof (@peak_le T d x ltac:(unfold width;lia)).
  pose proof (GuardDrop.covers d x).
  destruct t as [[] [w i]];unfold PeakEdit.change;cbn [vlevel_eval].
  - unfold edit. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val x (outside 1 k)),(val x (peak d));lia.
  - unfold vlevel_imax_nat. destruct (val x (outside 1 k));lia.
Qed.

Lemma obtain q z p : z<=b -> p<=c -> (q=true -> p<=b) ->
  good (paint c z p (cut (low k l q))).
Proof.
  intros zb pc pb.
  pose proof (@ManyTags.low_in k j l q jl ll ne) as mem.
  split.
  - apply (@ManyClass.formed k j l jl ll ne). exact (proj2 (PeakEdit.formed 1 k _)).
  - split.
    + apply (@ManyClass.height k j l jl ll ne);try lia.
      apply (@ManyClass.edit_depth k j l jl ll ne).
    + apply (@ManyClass.positive k j l jl ll ne);[lia|lia|lia|assumption|right].
      destruct (@ManyTags.probe k j l q jl ll ne) as (x & off & absent & quiet & [lo hi]).
      exists x. split;[|assumption].
      pose proof (@peak_paid (low k l q) x (proj1 (@exterior x off hi))) as top.
      pose proof (proj1 (bounds T Y x)).
      pose proof (@peak_lower T x Z ltac:(lia)).
      pose proof (@ManyClass.cut_carries k j l jl ll ne (low k l q) x
        (proj1 (@exterior x off hi))) as sig.
      assert (cheap:val x (core k j (cut (low k l q)))<=b).
      { unfold core. cbn [vlevel_eval]. rewrite absent.
        unfold vlevel_imax_nat. destruct (val x guard);lia. }
      assert (delay:0<nth T x 0 -> p<=b) by (destruct q;intuition lia).
      unfold coat. cbn [vlevel_eval]. rewrite off,!strat_numeral_eval.
      unfold vlevel_imax_nat. destruct (nth Z x 0),(nth T x 0);lia.
Qed.

Lemma zero_pair : valid k (origin k j l).
Proof.
  destruct (@ManyClass.winner k j l jl ll ne (mark k l) (@ManyTags.mark_in k j l jl ll ne))
    as (wf & dep & yes).
  unfold valid,origin,ManyWorld.high. cbn [fst snd].
  split;[assumption|]. split;[assumption|]. split;[assumption|].
  split;[now apply GuardRaise.scoped|].
  split;[unfold GuardRaise.shift;cbn [depth];lia|].
  apply (@GuardRaise.fails 1 k _ (fun E=>collapsed E) (or_introl eq_refl) wf).
Qed.

Lemma price_pair : valid k (ManyWorld.price k j l).
Proof.
  destruct (@ManyClass.winner k j l jl ll ne (mark k l) (@ManyTags.mark_in k j l jl ll ne))
    as (wf & dep & yes).
  unfold valid,ManyWorld.price,ManyWorld.high. cbn [fst snd].
  split;[assumption|]. split;[assumption|]. split;[assumption|].
  apply reject;[lia|lia|]. intros x seen off _.
  destruct (@ManyTags.mark_seen k l x ll seen). lia.
Qed.

Lemma west_pair : valid k (west k j l).
Proof.
  destruct (@obtain false b c ltac:(lia) ltac:(lia) ltac:(discriminate))
    as (wf & dep & yes).
  unfold valid,west. cbn [fst snd].
  split;[assumption|]. split;[assumption|]. split;[assumption|].
  apply reject;[lia|lia|]. intros x seen _ costs.
  destruct (@ManyTags.low_seen k l false x ll seen) as [on _].
  specialize (costs on). lia.
Qed.

Lemma east_pair : valid k (east k j l).
Proof.
  destruct (@obtain true 0 b ltac:(lia) ltac:(lia) ltac:(lia))
    as (wf & dep & yes).
  unfold valid,east. cbn [fst snd].
  split;[assumption|]. split;[assumption|]. split;[assumption|].
  apply reject;[lia|lia|]. intros x seen _ costs.
  destruct (@ManyTags.low_seen k l true x ll seen) as [on live].
  pose proof (proj2 (costs on) live). lia.
Qed.

Theorem all : Forall (ManyWorld.valid k) (pairs k j l).
Proof.
  unfold pairs.
  constructor;[apply zero_pair|]. constructor;[apply price_pair|].
  constructor;[apply west_pair|]. constructor;[apply east_pair|].
  constructor;[exact (@ManyClass.drop k j l jl ll ne)|].
  apply Forall_forall. intros r mem.
  apply in_map_iff in mem as [t [<- label]].
  exact (@ManyClass.win k j l jl ll ne t label).
Qed.
End Fixed.
Print Assumptions exterior.
Print Assumptions active.
Print Assumptions charged.
Print Assumptions reject.
Print Assumptions peak_paid.
Print Assumptions obtain.
Print Assumptions zero_pair.
Print Assumptions price_pair.
Print Assumptions west_pair.
Print Assumptions east_pair.
Print Assumptions all.
