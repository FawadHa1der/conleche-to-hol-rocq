(** Exact fixed-list complexity, including the origin check paid
    precisely when successor depth and marker count are positive. *)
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

From Joint Require Import FlatList.

From Joint Require FlatPrice.

From Joint Require Import FlatScan.
Local Abbreviation cost := FlatPrice.cost.


Lemma zero k u : vlevel_wf (width 0 k) u -> depth u<=width 0 k ->
  (any_axis (S k) u <-> total 0 k u).
Proof.
  intros wf small. rewrite (@DepthSmall.shallow 0 k u wf small).
  split.
  - intros [i [lt off]]. pose proof off as e. apply ZeroFace.zero in e as [orig _].
    split;[assumption|]. destruct (Nat.eq_dec i k) as [->|ne].
    + right;exists k;split;[lia|]. apply constant. intro t.
      rewrite !last. change (val (spike k t) u=val (spike k 0) u).
      destruct t;[reflexivity|]. rewrite (proj1 (@axis_test u k (S t) ltac:(lia)) off).
      rewrite <-orig at 1. apply ext. intro j. rewrite slot,nth_overflow by (cbn;lia).
      destruct (j=?k);reflexivity.
    + left;exists i. split;[lia|assumption].
  - intros [orig [[i [lt off]]|free]];[exists i;split;[lia|assumption]|].
    exists k. split;[lia|]. destruct (Nat.eq_dec (val (axis k) u) 0);[assumption|].
    exfalso. apply (@signal_on 0 k u orig);[cbn [Nat.add];lia|assumption].
Qed.

Theorem upper h k D : D<=width h k -> observes h k D (cost h k D) (total h k).
Proof.
  intro small. unfold cost. destruct (Nat.eqb_spec h 0) as [->|ne].
  - destruct (@ordinary 0 k D (S k)) as [qs [read [len good]]].
    exists qs,read. split;[assumption|]. intros u wf dep.
    rewrite (good u wf dep). apply zero;[assumption|lia].
  - assert (seen:observes h k D (h+k+S k) (fun u=>axes h k u \/ routes h k u)).
    { apply (@combine _ _ _ _ _ _ _ _ orb (ordinary h k D (h+k)) (lines h k D)).
      intros u wf dep p q a b. rewrite orb_true_iff,a,b. reflexivity. }
    replace (width h k+k) with (h+k+S k) by (unfold width;lia).
    apply (@combine _ _ _ _ _ _ _ _ andb seen (origin h k D)).
    intros u wf dep p q a b.
    rewrite andb_true_iff,a,b,(@DepthSmall.shallow h k u wf ltac:(lia)). tauto.
Qed.

Theorem optimal h k D n : D<=width h k ->
  (observes h k D n (total h k) <-> cost h k D<=n).
Proof.
  intro small. split.
  - intros [qs [read [<- ok]]]. exact (@FlatPrice.lower h k D qs read ok).
  - intro le. destruct (@upper h k D small) as [qs [read [len ok]]].
    exists (qs++repeat [] (n-cost h k D)),(fun rs=>read (firstn (length qs) rs)).
    split;[rewrite length_app,repeat_length;lia|]. intros u wf dep.
    unfold answer. rewrite map_app. replace (length qs) with
      (length (map (fun x=>val x u) qs)) by apply length_map.
    rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r. now apply ok.
Qed.

Lemma pad qs D u : answer qs (DepthFloor.pad D u)=answer qs u.
Proof. unfold answer. apply map_ext. intro x. apply DepthFloor.pad_eval. Qed.

Theorem exact h k D n : D<=width h k ->
  ((exists qs (read:list nat->bool),length qs=n /\
    forall u,vlevel_wf (width h k) u -> depth u=D ->
      (read (answer qs u)=true <-> total h k u)) <-> cost h k D<=n).
Proof.
  intro small. rewrite <-(@optimal h k D n small). split;intros [qs [read [len ok]]];
    exists qs,read;split;[exact len| |exact len|];intros u wf dep.
  - specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf) (DepthFloor.pad_depth dep)).
    rewrite pad,(@DepthFloor.pad_total h k D u wf) in ok. exact ok.
  - apply ok;auto;lia.
Qed.

Print Assumptions zero.
Print Assumptions upper.
Print Assumptions optimal.
Print Assumptions pad.
Print Assumptions exact.
