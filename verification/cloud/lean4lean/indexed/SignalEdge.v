(** The signal has no unmarked partner at width two. Saturating
    the separating pair at successor depth two avoids losing the
    low hit on the free input. *)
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
Local Abbreviation solves h k := (DepthTotal.bounded h k 0).

From Joint Require FlatLoud FlatQuiet FlatCost GuardRaise PeakStatic.
Local Abbreviation answer := PeakStatic.answer.

From Joint Require FilterHit.
From Joint Require Import FlatList.
From Joint Require Import WinnerHeight.
From Joint Require FlatZero RangeTotal PeakStaticTwo SignalTable.

From Joint Require Import SignalCap.
From Joint Require HeightPair.

Lemma short d : d<=2 ->
  total 1 0 (HeightPair.free 1 0 d) /\ ~ total 1 0 (HeightPair.charged 1 0 d).
Proof.
  intro le. destruct (HeightPair.scoped 1 0 d) as [wf wg].
  change (collapsed (PeakStatic.game 1 0 (HeightPair.free 1 0 d)) /\
    ~collapsed (PeakStatic.game 1 0 (HeightPair.charged 1 0 d))).
  rewrite (PeakStaticTwo.three wf),(PeakStaticTwo.three wg).
  destruct d as [|[|[|d]]];[ | | |lia];vm_compute;intuition lia.
Qed.

Lemma marked h k d : 0<h -> (h+k=1 -> d<=2) ->
  total h k (HeightPair.free h k d) /\ ~total h k (HeightPair.charged h k d).
Proof.
  intros pos small. destruct (Nat.eq_dec (h+k) 1).
  - replace h with 1 by lia. replace k with 0 by lia. apply short;auto.
  - apply HeightPair.different;lia.
Qed.

Lemma bare k :
  total 0 k VLZero /\ ~total 0 k (peak (S k)).
Proof.
  rewrite <-(@FlatZero.axes_all k VLZero I),
    <-(@FlatZero.axes_all k _ (@FlatLoud.peak_wf (S k) (S k) (le_n _))).
  split;[exists 0;split;[lia|reflexivity]|].
  intros [i [lt off]]. pose proof (@SignalRoute.peak_lower (S k) (axis i) i lt) as l.
  rewrite off in l. unfold axis in l. rewrite slot,Nat.eqb_refl in l. lia.
Qed.

Lemma coord H qs xs i : bounded H qs -> In xs qs -> nth i xs 0<=H.
Proof.
  intros all mem. apply Forall_forall with (x:=xs) in all;[|exact mem].
  destruct (lt_dec i (length xs)) as [inb|out].
  - apply Forall_forall with (x:=nth i xs 0) in all;[assumption|now apply nth_In].
  - rewrite nth_overflow by lia. lia.
Qed.

Print Assumptions short.
Print Assumptions marked.
Print Assumptions bare.
Print Assumptions coord.
