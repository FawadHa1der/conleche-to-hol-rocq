(** An optimal first list probes every outside coordinate except
    possibly one. On two untouched coordinates the hard inputs
    give identical first replies. *)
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
From Joint Require PairForce PairForceInjective PeakStatic.
Local Abbreviation answer := PeakStatic.answer.

Lemma equal_at h k i j x :
  nth (h+i) x 0=0 -> nth (h+j) x 0=0 ->
  val x (PairForce.hard h k i)=val x (PairForce.hard h k j).
Proof.
  intros ix jx.
  assert (same:forall z,nth z x 0=0 -> val x (other (h+k) z)=val x (peak (h+k))).
  { intros z off. destruct (bounds (h+k) z x) as [le [_ full]]. lia. }
  unfold PairForce.hard,OutsideHigh.cover. cbn [vlevel_eval].
  rewrite (same _ ix),(same _ jx),ix,jx. reflexivity.
Qed.

Definition absent h i (xs:list (list nat)) := forall x,In x xs -> nth (h+i) x 0=0.

Theorem unique k i j D n (xs:list (list nat)) (ys:list nat->list (list nat))
  (read:list nat->list nat->bool) :
  i<k -> j<k -> ccut 1 k<=D -> n<=amount 1 k+2 ->
  (forall rs,length xs+length (ys rs)<=n) ->
  (forall u,vlevel_wf (width 1 k) u -> depth u<=D ->
    let rs:=answer xs u in (read rs (answer (ys rs) u)=true <-> total 1 k u)) ->
  absent 1 i xs -> absent 1 j xs -> i=j.
Proof.
  intros il jl deep sharp size ok left right.
  apply (@PairForceInjective.injective k i j D n xs ys read il jl deep sharp size ok).
  unfold answer. apply map_ext_in. intros x mem. now apply equal_at;auto.
Qed.

Print Assumptions equal_at.
Print Assumptions unique.
