(** Exact adaptive price of total collapse for every depth. *)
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

Definition cost h k D :=
  if (h=?0) || (D<=?width h k) then FlatCost.cost h k else amount h k+2.

Theorem optimal h k D n :
  (exists a:machine n,DepthTotal.bounded h k D a) <-> cost h k D<=n.
Proof.
  unfold cost. destruct h as [|h].
  - exact (proj2 (FlatZero.bounded k n D)).
  - cbn [Nat.eqb orb]. destruct (Nat.leb_spec D (width (S h) k)).
    + now apply FlatCost.optimal.
    + apply RidgeTotal.optimal;lia.
Qed.

Theorem exact h k D n :
  (exists a:machine n,forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u)) <-> cost h k D<=n.
Proof.
  rewrite <-optimal. split;intros [a ok];exists a.
  - exact (proj1 (@DepthFloor.padding h k D n a) ok).
  - exact (proj2 (@DepthFloor.padding h k D n a) ok).
Qed.

Print Assumptions optimal.
Print Assumptions exact.
