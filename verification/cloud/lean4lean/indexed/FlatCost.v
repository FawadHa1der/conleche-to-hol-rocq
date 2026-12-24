(** The adaptive cost is constant across the entire shallow depth
    interval. Exact-depth and at-most-depth promises give the same
    answer. The lower bounds use only depth-zero inputs. *)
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

From Joint Require FlatLoud FlatFork FlatUpper.

Definition cost h k :=
  if (1<?h) && (0<?k) then S (width h k) else width h k.

Theorem upper h k :
  exists a:machine (cost h k),DepthTotal.bounded h k (width h k) a.
Proof.
  unfold cost. destruct (Nat.ltb_spec 1 h).
  - destruct (Nat.ltb_spec 0 k);[apply DepthSmall.linear|].
    replace k with 0 by lia. apply FlatUpper.center;lia.
  - destruct h as [|[|h]];[apply FlatUpper.none|apply FlatUpper.one_marker|lia].
Qed.

Theorem lower h k D n (a:machine n) : DepthTotal.bounded h k D a -> cost h k<=n.
Proof.
  intro ok. assert (zero:solves h k a) by (intros u wf le;apply ok;auto;lia).
  unfold cost. destruct (Nat.ltb_spec 1 h),(Nat.ltb_spec 0 k);
    try exact (FlatLoud.lower zero). now apply (@FlatFork.lower h k n a).
Qed.

Theorem optimal h k D n : D<=width h k ->
  ((exists a:machine n,DepthTotal.bounded h k D a) <-> cost h k<=n).
Proof.
  intro small. split.
  - intros [a ok]. exact (lower ok).
  - intro le. destruct (upper h k) as [a ok].
    destruct (@FilterLight.widen n _ a le) as [b eq].
    exists b. intros u wf dep. rewrite eq. apply ok;auto;lia.
Qed.

Theorem exact h k D n : D<=width h k ->
  ((exists a:machine n,forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u)) <-> cost h k<=n).
Proof.
  intro small. rewrite <-(@optimal h k D n small). split;intros [a ok];exists a.
  - exact (proj1 (@DepthFloor.padding h k D n a) ok).
  - exact (proj2 (@DepthFloor.padding h k D n a) ok).
Qed.

Print Assumptions upper.
Print Assumptions lower.
Print Assumptions optimal.
Print Assumptions exact.
