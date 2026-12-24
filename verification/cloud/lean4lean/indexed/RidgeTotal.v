(** The exponential regime starts exactly one successor above
    the arity. The upper bound remains unchanged for every larger
    ceiling. At arity two the unrestricted optimum also costs two. *)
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

From Joint Require RidgeLower DepthSmall TripleFill FilterLight.

Theorem optimal h k D n : 0<h -> bcut h k<=D ->
  ((exists a:machine n,DepthTotal.bounded h k D a) <-> amount h k+2<=n).
Proof.
  intros pos room. split.
  - intros [a ok]. exact (@RidgeLower.lower h k D n a collapsed pos room (or_introl eq_refl) ok).
  - intro le. destruct (@DepthTotal.upper h k D pos) as [a ok].
    destruct (@FilterLight.widen n _ a le) as [b eq]. exists b. intros u wf dep.
    rewrite eq. now apply ok.
Qed.

Theorem exact h k D n : 0<h -> bcut h k<=D ->
  ((exists a:machine n,forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u)) <-> amount h k+2<=n).
Proof.
  intros pos room. rewrite <-(@optimal h k D n pos room).
  split;intros [a ok];exists a.
  - exact (proj1 (@DepthFloor.padding h k D n a) ok).
  - exact (proj2 (@DepthFloor.padding h k D n a) ok).
Qed.

(** For positive k the single successor crossing the threshold
    costs at least A-(h+k) additional questions. *)
Theorem jump h k : 0<h -> 0<k ->
  (exists a:machine (width h k+1),DepthTotal.bounded h k (width h k) a) /\
  forall n (a:machine n), DepthTotal.bounded h k (bcut h k) a ->
    width h k+1+k<=amount h k+2 /\ amount h k+2<=n.
Proof.
  intros pos out. split.
  - rewrite Nat.add_1_r. apply DepthSmall.linear.
  - intros n a ok. split.
    + unfold width. pose proof (@TripleFill.margin h k pos out). lia.
    + apply (proj1 (@optimal h k (bcut h k) n pos (le_n _))). now exists a.
Qed.

Print Assumptions optimal.
Print Assumptions exact.
Print Assumptions jump.
