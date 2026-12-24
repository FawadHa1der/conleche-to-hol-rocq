(** Fixed lists attaining the optimal maximum coordinate. The cost
    of the general table is independent of the supplied depth. *)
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

Definition cap h k D :=
  if h=?0 then 1 else if h+k=?1 then Nat.min (S (S D)) 4 else S (S D).
Definition fixed h k D H :=
  exists qs read,bounded H qs /\ works h k D qs read.
Definition controlled h k D H :=
  exists n (a:machine n),DepthTotal.bounded h k D a /\
    forall u,bounded H (HiddenCount.transcript a u).

Lemma play h k D H : fixed h k D H -> controlled h k D H.
Proof.
  intros (qs & read & height & ok). exists (length qs),(ask qs read).
  split.
  - intros u wf dep. rewrite (proj1 (plays _ _ _)). now apply ok.
  - intro u. now rewrite (proj2 (plays _ _ _)).
Qed.

Lemma zero k D : fixed 0 k D 1.
Proof.
  exists (map axis (seq 0 (S k))),(fun rs=>existsb (Nat.eqb 0) rs).
  split.
  - apply Forall_forall. intros x mem. apply in_map_iff in mem as [i [<- m]].
    unfold axis,spike. apply Forall_app. split;[clear m;induction i;constructor;auto;lia|repeat constructor].
  - intros u wf dep. rewrite <-(@FlatZero.axes_all k u wf). unfold PeakStatic.answer.
    rewrite existsb_exists,map_map. split.
    + intros [x [mem hit]]. apply in_map_iff in mem as [i [<- m]]. apply in_seq in m.
      exists i. split;[lia|]. apply Nat.eqb_eq in hit. symmetry;assumption.
    + intros [i [lt free]]. exists (val (axis i) u). split.
      * apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
      * now rewrite free.
Qed.

Lemma two D : fixed 1 0 D 4.
Proof.
  exists [[];[1];[1;4]], (fun xs=>match xs with
    | [x;y;z] => (x=?0) && (y<=?3) && ((y=?0) || (z<?4))
    | _=>false end).
  split;[repeat constructor|]. intros u wf dep.
  change (PeakMachine.total 1 0 u) with (collapsed (PeakStatic.game 1 0 u)).
  rewrite (PeakStaticTwo.three wf). cbn [PeakStatic.answer map].
  rewrite !andb_true_iff,orb_true_iff,!Nat.eqb_eq,Nat.leb_le,Nat.ltb_lt. tauto.
Qed.

Theorem table h k D :
  exists qs read,length qs=WinnerExact.budget (width h k) /\
    bounded (S (S D)) qs /\ works h k D qs read.
Proof.
  destruct (proj2 (@RangeTotal.optimal h k D _ ) (le_n _)) as [a ok].
  destruct (@SignalTable.fixed (width h k) D _ a) as [read eq].
  destruct (SignalTable.shape (width h k) D) as [len small].
  exists (SignalTable.samples (width h k) D),read.
  split;[exact len|]. split;[exact small|]. intros u wf dep. rewrite eq by assumption. now apply ok.
Qed.

Theorem upper h k D : fixed h k D (cap h k D).
Proof.
  destruct (table h k D) as (qs & read & _ & small & ok).
  assert (full:fixed h k D (S (S D))) by (now exists qs,read).
  unfold cap. destruct (Nat.eqb_spec h 0) as [->|pos];[apply zero|].
  destruct (Nat.eqb_spec (h+k) 1) as [one|many];[|assumption].
  destruct (le_dec (S (S D)) 4);[now rewrite Nat.min_l by lia|].
  rewrite Nat.min_r by lia. replace h with 1 by lia. replace k with 0 by lia. apply two.
Qed.

Print Assumptions play.
Print Assumptions zero.
Print Assumptions two.
Print Assumptions table.
Print Assumptions upper.
