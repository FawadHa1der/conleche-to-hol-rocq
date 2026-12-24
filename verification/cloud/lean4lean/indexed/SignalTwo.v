(** Both resources are simultaneously optimal at width two.
    The shorter height threshold is valid only at shallow depth. *)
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

From Joint Require SignalExact.

Definition first q : machine 2 :=
  query [1;q] (fun y=>query (if y<?q then [] else [1]) (fun z=>stop (z=?0))).

Lemma line_test u q : val [1] u<q -> val [1] u<4 ->
  (val [1;q] u<q <-> val [1;4] u<4).
Proof.
  intros lo hi. assert (base:val (line 1 0 0 0) u=val [1] u)
    by (rewrite top_base;reflexivity).
  pose proof (@ray_test 1 0 0 u q ltac:(lia)) as a.
  pose proof (@ray_test 1 0 0 u 4 ltac:(lia)) as b.
  exact (iff_trans (iff_sym a) b).
Qed.

Theorem decide D : DepthTotal.bounded 1 0 D (first (cap 1 0 D)).
Proof.
  intros u wf dep. change (total 1 0 u) with (collapsed (PeakStatic.game 1 0 u)).
  rewrite (PeakStaticTwo.three wf).
  assert (small : val [1] u<=val [1;4] u).
  { apply GuardLimit.monotone. intros [|[|[|i]]];cbn;lia. }
  assert (low : val [] u<=val [1] u).
  { apply GuardLimit.monotone. intros [|i];cbn;lia. }
  change (cap 1 0 D) with (Nat.min (S (S D)) 4).
  cbn [first run]. rewrite Nat.eqb_eq.
  destruct (le_dec 4 (S (S D))) as [big|little].
  - rewrite Nat.min_r by lia. destruct (Nat.ltb_spec (val [1;4] u) 4);lia.
  - rewrite Nat.min_l by lia.
    pose proof (@DepthSmall.bases 1 0 u wf 0 (le_n _)) as cost.
    rewrite top_base in cost. change (val [1] u<=S (depth u)) in cost.
    pose proof (@line_test u (S (S D)) ltac:(lia) ltac:(lia)).
    destruct (Nat.ltb_spec (val [1;S (S D)] u) (S (S D)));lia.
Qed.

Theorem simultaneous D :
  let q:=cap 1 0 D in
  DepthTotal.bounded 1 0 D (first q) /\
  (forall u,bounded q (transcript (first q) u)) /\
  RangeTotal.cost 1 0 D=2 /\
  forall H,SignalExact.fits 1 0 D H -> q<=H.
Proof.
  intros q. split;[apply decide|]. split.
  - intro u. assert (one:1<=q) by (change (1<=Nat.min (S (S D)) 4);lia).
    cbn [first transcript]. destruct (_<?_);unfold bounded;repeat first [apply Forall_cons | apply Forall_nil | lia].
  - split;[unfold RangeTotal.cost;destruct (_||_);reflexivity|apply SignalExact.lower].
Qed.

Print Assumptions line_test.
Print Assumptions decide.
Print Assumptions simultaneous.
