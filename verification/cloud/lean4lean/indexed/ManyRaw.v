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
From Joint Require Import ManyWorld.
From Joint Require ManyTags.
Section Fixed.
Variables (k j l:nat).
Hypotheses (jl:j<k) (ll:l<k) (ne:j<>l).
Local Abbreviation d := (width 1 k).
Local Abbreviation b := (bcut 1 k).
Local Abbreviation c := (ccut 1 k).
Local Abbreviation ref := (PeakEdit.ref 1 k).
Local Abbreviation cut := (PeakEdit.change 1 k).
Local Abbreviation paint := (coat k j l).
Variable x:list nat.
Local Abbreviation M := (nth 0 x 0).
Local Abbreviation Y := (nth (1+j) x 0).
Local Abbreviation Z := (nth (1+l) x 0).
Local Abbreviation T := (nth (1+k) x 0).
Local Abbreviation raw u := (val x (core k j u)).
Local Abbreviation R := (raw ref).
Local Abbreviation G := (val x (other (1+k) (1+j))).
Local Abbreviation B := (val x (ManyWorld.base k j l)).
Local Abbreviation sep := (SidePack.separates x).
Local Abbreviation loss := (SideWeight.evicts (ManyWorld.base k j l) x).

Definition floors m z p :=
  Nat.max (vlevel_imax_nat m M)
    (Nat.max (vlevel_imax_nat z Z) (vlevel_imax_nat (vlevel_imax_nat p T) Z)).

Lemma value m z p u :
  val x (paint m z p u)=Nat.max (raw u) (floors m z p).
Proof.
  unfold coat,floors. cbn [vlevel_eval]. now rewrite !strat_numeral_eval.
Qed.

Lemma gap t : raw (cut t)<=R /\ R<=S (raw (cut t)).
Proof.
  assert (once:forall n w i,val x (reference n)<=S (val x (edit n w i))).
  { intros. apply MarkerRepair.one_unit. }
  pose proof (PeakEdit.below 1 k t x).
  assert (le:val x ref<=S (val x (cut t))).
  { destruct t as [[] [w i]];unfold PeakEdit.ref,PeakEdit.change,GuardDrop.drop;
      cbn [vlevel_eval];[specialize (once d w i)|specialize (once 1 w i)];
      unfold vlevel_imax_nat;destruct (val x (outside 1 k));lia. }
  unfold core. cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct G;split;lia.
Qed.

Lemma seen t : raw (cut t)<>R -> PeakPack.seen 1 k t x.
Proof.
  intros diff eq. apply diff. unfold core. cbn [vlevel_eval]. now rewrite eq.
Qed.

Lemma marked : raw (cut (mark k l))<>R -> 0<M /\ 0<Z.
Proof. intro diff. exact (@ManyTags.mark_seen k l x ll (seen diff)). Qed.

Lemma light q : raw (cut (low k l q))<>R -> 0<Z /\ (if q then 0<T else T=0).
Proof. intro diff. exact (@ManyTags.low_seen k l q x ll (seen diff)). Qed.

Lemma free t : In t (short 1 k j) -> 0<Y -> raw (cut t)=R.
Proof.
  intros mem live. destruct (Nat.eq_dec (raw (cut t)) R) as [ok|diff];[assumption|].
  apply filter_In in mem as [_ keep]. apply seen in diff. exfalso.
  destruct t as [[|] [w i]];apply PeakPack.region in diff as [ext [mask _]].
  - unfold FilterBudget.keep in keep. cbn [fst snd andb] in keep.
    assert (mem:In (1+j) (positions w)).
    { rewrite <-mask. apply ManyTags.present;[unfold width;lia|assumption]. }
    apply FilterCount.here in mem. now rewrite mem in keep.
  - pose proof (@outer_lower 1 k x j jl). lia.
Qed.

Lemma free_price : 0<Y -> c<R.
Proof.
  intro pos. unfold core. cbn [vlevel_eval]. rewrite DeepPoint.raised. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct Y;lia.
Qed.

Lemma signal : 0<M -> T<=R.
Proof.
  intro pos. pose proof (@WinnerPeak.included (1+k) (1+j) 0 x ltac:(lia) ltac:(lia)).
  unfold core,PeakEdit.ref,PeakEdit.wire. cbn [vlevel_eval gate].
  unfold vlevel_imax_nat. destruct G,M;lia.
Qed.

Lemma release : 0<Y -> raw (GuardDrop.drop 1 k)=R.
Proof.
  intro live. pose proof (@outer_lower 1 k x j jl).
  pose proof (@peak_lower d x (1+k) ltac:(unfold width;lia)).
  pose proof (GuardDrop.covers d x).
  pose proof (@peak_lower d x 0 ltac:(unfold width;lia)).
  assert (eq:val x (GuardDrop.drop 1 k)=val x ref).
  { unfold PeakEdit.ref,PeakEdit.wire,GuardDrop.drop. cbn [vlevel_eval gate].
    unfold vlevel_imax_nat. destruct (val x (outside 1 k)),M;lia. }
  unfold core. cbn [vlevel_eval]. now rewrite eq.
Qed.
End Fixed.
Print Assumptions value.
Print Assumptions gap.
Print Assumptions seen.
Print Assumptions marked.
Print Assumptions light.
Print Assumptions free.
Print Assumptions free_price.
Print Assumptions signal.
Print Assumptions release.
