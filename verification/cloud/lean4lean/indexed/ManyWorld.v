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
Definition mark k l := (true,(code (width 1 k) (SignalRoute.line 0 (1+l) 0 1),0)).
Definition low k l (q:bool) := TripleRow.token 1 k l q (1+l).

Definition core k j u :=
  VLMax (VLIMax u (other (1+k) (1+j)))
    (VLIMax (DeepPoint.add (ccut 1 k) (VLParam (1+j))) (VLParam (1+j))).
Definition coat k j l m z p u :=
  VLMax (core k j u)
    (VLMax (VLIMax (strat_numeral m) (VLParam 0))
      (VLMax (VLIMax (strat_numeral z) (VLParam (1+l)))
        (VLIMax (VLIMax (strat_numeral p) (VLParam (1+k))) (VLParam (1+l))))).

Definition valid k (r:VLevel*VLevel) :=
  vlevel_wf (width 1 k) (fst r) /\ depth (fst r)<=ccut 1 k /\ total 1 k (fst r) /\
  vlevel_wf (width 1 k) (snd r) /\ depth (snd r)<=ccut 1 k /\ ~total 1 k (snd r).
Section Family.
Variables (k j l:nat).
Local Abbreviation b := (bcut 1 k).
Local Abbreviation c := (ccut 1 k).
Local Abbreviation paint := (coat k j l).
Local Abbreviation cut := (PeakEdit.change 1 k).
Definition base := paint b c c (PeakEdit.ref 1 k).
Definition high t := (paint b c c (cut t),base).
Definition wire := (paint b c c (GuardDrop.drop 1 k),base).
Definition origin := (fst (high (mark k l)),GuardRaise.shift (fst (high (mark k l)))).
Definition price := (fst (high (mark k l)),paint c c c (cut (mark k l))).
Definition west := (paint c b c (cut (low k l false)),paint c c c (cut (low k l false))).
Definition east := (paint c 0 b (cut (low k l true)),paint c 0 c (cut (low k l true))).
Definition pairs := origin::price::west::east::wire::map high (short 1 k j).
End Family.

Lemma size k j l : j<k -> length (pairs k j l)=amount 1 k+3.
Proof.
  intro jl. unfold pairs. rewrite !length_cons,length_map.
  pose proof (@PairForceCount.narrow k j jl). lia.
Qed.
Print Assumptions size.
