(** Sharp small dimensions. With one marker the silent-signal
    case can fold the remaining marker axis into the top line.
    With no outside coordinates, ask that line first. *)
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

From Joint Require FlatLoud FlatFork.

Definition plain d:=check_axes d stop false.

Lemma scan_plain d u : run (plain d) u=true <-> any_axis d u.
Proof.
  unfold plain. rewrite (@scan d _ stop u False ltac:(intro;cbn;tauto)).
  intuition discriminate.
Qed.

Lemma single k u : val (axis (1+k)) u=0 ->
  (axes 1 k u \/ routes 1 k u <-> free_line 1 k (S k) u).
Proof.
  intro off. rewrite signal_off by assumption. split;[|auto].
  intros [[i [lt zero]]|free];[|assumption].
  assert (i=0) by lia. subst. exists k. split;[lia|].
  apply constant. intro t. rewrite !last.
  assert (e:forall z,GuardSignal.ray 1 k z=line 0 (S k) 0 z).
  { intro z. unfold line. cbn. now rewrite Nat.sub_0_r. }
  rewrite !e.
  now rewrite !pair_zero by (try lia;assumption).
Qed.

Lemma one_marker k : exists a:machine (width 1 k),DepthTotal.bounded 1 k (width 1 k) a.
Proof.
  destruct (@FilterLight.widen (S k) _ (plain (1+k)) ltac:(lia)) as [axes_test eq].
  exists (query (axis (1+k)) (fun z=>if z=?0 then lines 1 k (S (width 1 k)) (S k) false
    else axes_test)).
  intros u wf small. cbn [run]. destruct (Nat.eqb_spec (val (axis (1+k)) u) 0) as [zero|on].
  - rewrite (@DepthSmall.shallow 1 k u wf small),(@single k u zero).
    assert (off:val [] u=0) by (now apply ZeroFace.zero in zero as [zero _]).
    assert (cap:forall j,j<=k -> val (line 1 k j 0) u<=S (width 1 k)).
    { intros j lt. pose proof (@DepthSmall.bases 1 k u wf j lt);lia. }
    rewrite (@FilterHeavy.rays 1 k _ u cap _ (le_n _)). intuition discriminate.
  - rewrite eq,<-(@FilterTotal.light_axes 1 k u wf ltac:(lia)),scan_plain. reflexivity.
Qed.

Lemma center h : 0<h ->
  exists a:machine (width h 0),DepthTotal.bounded h 0 (width h 0) a.
Proof.
  intro pos. destruct (@FilterLight.widen (h+0) _ (plain (h+0)) ltac:(lia)) as [axes_test eq].
  destruct (@FilterLight.widen (h+0) _ (query [] (fun z=>stop (z=?0))) ltac:(lia)) as [origin eq0].
  set (q:=S (S (width h 0))).
  exists (query (line h 0 0 q) (fun t=>if t<?q then origin else axes_test)).
  intros u wf small.
  assert (price:val (line h 0 0 0) u<q).
  { pose proof (@DepthSmall.bases h 0 u wf 0 (le_n _)). unfold q;lia. }
  assert (only:routes h 0 u <-> val (line h 0 0 q) u<q).
  { rewrite <-(@ray_test h 0 0 u q price). split.
    - intros [j [le free]]. replace j with 0 in free by lia. assumption.
    - intro;exists 0;auto. }
  rewrite (@DepthSmall.shallow h 0 u wf small),only. cbn [run].
  destruct (Nat.ltb_spec (val (line h 0 0 q) u) q).
  - rewrite eq0. cbn [run]. rewrite Nat.eqb_eq. tauto.
  - rewrite eq,scan_plain. change (any_axis (h+0) u) with (axes h 0 u).
    assert (axes h 0 u -> val [] u=0).
    { intros [i [_ off]]. now apply ZeroFace.zero in off as [off _]. }
    intuition lia.
Qed.

Lemma none k : exists a:machine (width 0 k),DepthTotal.bounded 0 k (width 0 k) a.
Proof.
  destruct (@FilterLight.widen k _ (plain k) ltac:(lia)) as [axes_test eq].
  exists (query (axis k) (fun z=>if z=?0 then PeakMachine.ignore k true else axes_test)).
  intros u wf small. cbn [run]. destruct (Nat.eqb_spec (val (axis k) u) 0) as [zero|on].
  - rewrite PeakMachine.ignored,(@DepthSmall.shallow 0 k u wf small).
    assert (off:val [] u=0) by (now apply ZeroFace.zero in zero as [off _]).
    split;[intro|auto]. split;[assumption|right]. exists k. split;[lia|].
    apply constant. intro t. rewrite !last.
    change (val (spike k t) u=val (spike k 0) u). destruct t;[reflexivity|].
    rewrite (proj1 (@axis_test u k (S t) ltac:(lia)) zero).
    rewrite <-off at 1. apply ext. intro j. rewrite slot,nth_overflow by (cbn;lia).
    destruct (j=?k);reflexivity.
  - rewrite eq,<-(@FilterTotal.light_axes 0 k u wf ltac:(cbn [Nat.add];lia)),scan_plain.
    reflexivity.
Qed.

Print Assumptions scan_plain.
Print Assumptions single.
Print Assumptions one_marker.
Print Assumptions center.
Print Assumptions none.
