(** One synchronization suffices throughout the shallow range.
    With outside coordinates, read the signal, then a single fixed
    list for its branch. Without them use the marker line first. *)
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
Local Unset Lia Cache.
From Joint Require Import WinnerHeight.
From Joint Require FlatUpper FlatCost FlatZero RangeTotal SignalCap.

From Joint Require Import JointDeepBounds.

From Joint Require Import FlatList.
From Joint Require FlatFixed FlatPrice SignalExact PeakStatic JointFlat.
From Joint Require Import JointFlatList.
From Joint Require Phases PhaseSerial PhaseExact.

Local Abbreviation cap := SignalCap.cap.
Local Abbreviation cost := RangeTotal.cost.

Lemma lines h k D : 0<h -> D<=width h k ->
  observes h k D (S k) (free_line h k (S k)).
Proof.
  intros pos room. destruct (@routes_at h k D pos room) as (qs & f & len & safe & ok).
  exists qs,f. split;[assumption|]. split;[assumption|]. intros u wf dep.
  rewrite (ok u wf dep). unfold routes,free_line.
  split;intros [j [lt hit]];exists j;split;[lia|assumption|lia|assumption].
Qed.

Lemma signal h k D n P : 0<h -> D<=width h k -> h+k<=n ->
  observes h k D n P ->
  (forall u,val (axis (h+k)) u=0 -> (axes h k u \/ routes h k u <-> P u)) ->
  Phases.two h k D (S n) (cap h k D).
Proof.
  intros pos room enough (xs & f & xlen & low & ok) off.
  destruct (@ordinary h k D (h+k)) as (ys & g & ylen & high & test).
  exists [axis (h+k)],(fun rs=>if hd 0 rs=?0 then xs else ys),
    (fun rs=>if hd 0 rs=?0 then f else g).
  split.
  { constructor;[apply axis_ok;rewrite (@JointFlat.height_pos h k D pos room);lia|constructor]. }
  split.
  { intro rs. destruct (hd 0 rs=?0);split;[cbn [length];lia|exact low|cbn [length];lia|exact high]. }
  intros u wf dep. cbn [PeakStatic.answer map hd].
  destruct (Nat.eqb_spec (val (axis (h+k)) u) 0) as [zero|on].
  - rewrite (@DepthSmall.shallow h k u wf ltac:(lia)),(off u zero),(ok u wf dep).
    assert (orig:val [] u=0) by (now apply ZeroFace.zero in zero as [zero _]).
    tauto.
  - rewrite (test u wf dep),<-(@FilterTotal.light_axes h k u wf ltac:(lia)). reflexivity.
Qed.

Lemma mixed h k D : 0<h -> D<=width h k ->
  Phases.two h k D (S (width h k)) (cap h k D).
Proof.
  intros pos room. replace (width h k) with (h+S k) by (unfold width;lia).
  apply (@signal h k D (h+S k) (fun u=>any_axis h u \/ free_line h k (S k) u)
    pos room ltac:(lia));[|exact (@signal_off h k)].
  apply (@combine _ _ _ _ _ _ _ _ orb (ordinary h k D h) (@lines h k D pos room)).
  intros u wf dep p q a b. rewrite orb_true_iff,a,b. reflexivity.
Qed.

Lemma bare k D : Phases.two 0 k D (cost 0 k D) (cap 0 k D).
Proof.
  destruct (@ordinary 0 k D (S k)) as (xs & f & len & safe & ok).
  exists [],(fun _=>xs),(fun _=>f). split;[constructor|]. split.
  - intro rs. split;[rewrite len;apply le_n|exact safe].
  - intros u wf dep. cbv zeta. rewrite (ok u wf dep). now apply FlatZero.axes_all.
Qed.

Lemma center h D : 0<h -> D<=width h 0 ->
  Phases.two h 0 D (width h 0) (cap h 0 D).
Proof.
  intros pos room.
  destruct (@ordinary h 0 D (h+0)) as (xs & f & len & safe & ok).
  set (q:=S (S D)).
  exists [line h 0 0 q],(fun rs=>if hd 0 rs<?q then [[]] else xs),
    (fun rs=>if hd 0 rs<?q then fun ss=>hd 1 ss=?0 else f).
  split.
  { rewrite (@JointFlat.height_pos h 0 D pos room). constructor;[apply line_ok;unfold q;lia|constructor]. }
  split.
  { intro rs. destruct (hd 0 rs<?q);split;
      [unfold width;cbn [length];lia|repeat constructor|rewrite len;apply le_n|exact safe]. }
  intros u wf dep. cbn [PeakStatic.answer map hd].
  assert (price:val (line h 0 0 0) u<q).
  { pose proof (@DepthSmall.bases h 0 u wf 0 (le_n _)). unfold q;lia. }
  assert (only:routes h 0 u <-> val (line h 0 0 q) u<q).
  { rewrite <-(@ray_test h 0 0 u q price). split.
    - intros [j [le free]]. replace j with 0 in free by lia. assumption.
    - intro;exists 0;auto. }
  rewrite (@DepthSmall.shallow h 0 u wf ltac:(lia)),only.
  destruct (Nat.ltb_spec (val (line h 0 0 q) u) q).
  - cbn [PeakStatic.answer map hd]. rewrite Nat.eqb_eq. tauto.
  - rewrite (ok u wf dep). change (any_axis (h+0) u) with (axes h 0 u).
    assert (axes h 0 u -> val [] u=0).
    { intros [i [_ off]]. now apply ZeroFace.zero in off as [off _]. }
    intuition lia.
Qed.

Theorem upper h k D : D<=width h k ->
  Phases.two h k D (cost h k D) (cap h k D).
Proof.
  intro room. destruct h as [|h];[apply bare|].
  unfold cost. rewrite (proj2 (Nat.leb_le _ _) room),orb_true_r.
  unfold FlatCost.cost.
  destruct (Nat.ltb_spec 1 (S h)) as [many|one].
  - destruct k as [|k];[apply center;lia|apply mixed;lia].
  - replace h with 0 in * by lia.
    apply (@signal 1 k D (1+k) (free_line 1 k (S k)) ltac:(lia) room (le_n _)).
    + apply lines;lia.
    + exact (@FlatUpper.single k).
Qed.

Theorem rectangle h k D n H (P:VLevel->Prop) : D<=width h k ->
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  (PhaseExact.two h k P n H <-> cost h k D<=n /\ cap h k D<=H).
Proof.
  intros room inc lim. rewrite (@PhaseExact.twice h k D n H P inc lim).
  split;[apply PhaseSerial.two_lower|]. intros [count height].
  exact (PhaseSerial.two_grow count height (@upper h k D room)).
Qed.

Print Assumptions lines.
Print Assumptions signal.
Print Assumptions mixed.
Print Assumptions bare.
Print Assumptions center.
Print Assumptions upper.
Print Assumptions rectangle.
