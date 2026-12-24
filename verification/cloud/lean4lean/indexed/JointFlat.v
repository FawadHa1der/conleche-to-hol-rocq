(** Joint attainment at shallow depth. The usual axis-first tree
    can lower every line threshold from U+2 to D+2. Bound all
    branches, including padding and replies from no legal input. *)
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

Local Abbreviation height D := (S (S D)).

Definition optimal h k D n H :=
  exists a:machine n, DepthTotal.bounded h k D a /\ legal H a.

Lemma plain_tree n b H : 1<=H -> n<=b ->
  exists a:machine b, (forall u,run a u=true <-> any_axis n u) /\ legal H a.
Proof.
  intros pos le.
  destruct (@widen H b _ (FlatUpper.plain n) ltac:(lia)
    (@plain H n false pos)) as [a [eq safe]].
  exists a. split;[|exact safe]. intro u. rewrite eq. apply FlatUpper.scan_plain.
Qed.

Lemma axes_ok H n r (next:bool->machine r) seen :
  1<=H -> (forall flag,legal H (next flag)) -> legal H (check_axes n next seen).
Proof.
  intros pos rest. revert seen. induction n as [|n ih];intro seen;[apply rest|].
  split;[apply axis_ok;assumption|intro;apply ih].
Qed.

Lemma lines_ok h k D n seen : legal (height D) (lines h k (S D) n seen).
Proof.
  revert seen. induction n as [|n ih];intro seen;[exact I|].
  split;[apply line_ok;lia|intro;apply ih].
Qed.

Lemma rays h k D u : vlevel_wf (width h k) u -> depth u<=D ->
  forall seen,run (lines h k (S D) (S k) seen) u=true <->
    seen=true \/ free_line h k (S k) u.
Proof.
  intros wf dep. apply FilterHeavy.rays;[|lia].
  intros j lt. pose proof (@DepthSmall.bases h k u wf j lt). lia.
Qed.

(** The continuation after a free signal. *)
Definition silent h k D n (a:machine n) :=
  forall u,vlevel_wf (width h k) u -> depth u<=D -> val (axis (h+k)) u=0 ->
    (run a u=true <-> axes h k u \/ routes h k u).

Lemma single k D : exists a:machine (S k), silent 1 k D a /\ legal (height D) a.
Proof.
  exists (lines 1 k (S D) (S k) false). split;[|apply lines_ok].
  intros u wf dep zero. rewrite (@FlatUpper.single k u zero),(@rays 1 k D u wf dep).
  intuition discriminate.
Qed.

Lemma mixed h k D : exists a:machine (h+S k), silent h k D a /\ legal (height D) a.
Proof.
  exists (check_axes h (lines h k (S D) (S k)) false).
  split;[|apply axes_ok;[lia|intro;apply lines_ok]].
  intros u wf dep zero. rewrite (@signal_off h k u zero),
    (@scan h (S k) (lines h k (S D) (S k)) u (free_line h k (S k) u)
      (@rays h k D u wf dep)).
  intuition discriminate.
Qed.

Lemma assemble h k D n : D<=width h k -> h+k<=n ->
  (exists a:machine n,silent h k D a /\ legal (height D) a) ->
  optimal h k D (S n) (height D).
Proof.
  intros room enough [a [ok a_safe]].
  destruct (@plain_tree (h+k) n (height D) ltac:(lia) enough) as [b [test b_safe]].
  exists (query (axis (h+k)) (fun z=>if z=?0 then a else b)). split.
  - intros u wf dep. cbn [run].
    destruct (Nat.eqb_spec (val (axis (h+k)) u) 0) as [zero|on].
    + rewrite (@DepthSmall.shallow h k u wf ltac:(lia)),(ok u wf dep zero).
      assert (off:val [] u=0) by (now apply ZeroFace.zero in zero as [zero _]).
      tauto.
    + rewrite test,<-(@FilterTotal.light_axes h k u wf ltac:(lia)). reflexivity.
  - split;[apply axis_ok;lia|intro z;destruct (z=?0);assumption].
Qed.

(** Without outside coordinates the marker line goes first.
    If the line is constant, only the zero-origin check remains. *)
Lemma center h D : 0<h -> D<=width h 0 -> optimal h 0 D (width h 0) (height D).
Proof.
  intros pos room.
  destruct (@plain_tree (h+0) (h+0) (height D) ltac:(lia) (le_n _)) as [a [axes_eq first_ok]].
  assert (origin:legal (height D) (query [] (fun z=>stop (z=?0)))) by (split;[constructor|intro;exact I]).
  destruct (@widen (height D) (h+0) 1 _ ltac:(lia) origin) as [b [zero_eq second_ok]].
  set (q:=height D).
  exists (query (line h 0 0 q) (fun t=>if t<?q then b else a)). split.
  - intros u wf dep.
    assert (price:val (line h 0 0 0) u<q).
    { pose proof (@DepthSmall.bases h 0 u wf 0 (le_n _)). unfold q;lia. }
    assert (only:routes h 0 u <-> val (line h 0 0 q) u<q).
    { rewrite <-(@ray_test h 0 0 u q price). split.
      - intros [j [le free]]. replace j with 0 in free by lia. assumption.
      - intro;exists 0;auto. }
    rewrite (@DepthSmall.shallow h 0 u wf ltac:(lia)),only. cbn [run].
    destruct (Nat.ltb_spec (val (line h 0 0 q) u) q).
    + rewrite zero_eq. cbn [run]. rewrite Nat.eqb_eq. tauto.
    + rewrite axes_eq. change (any_axis (h+0) u) with (axes h 0 u).
      assert (axes h 0 u -> val [] u=0).
      { intros [i [_ off]]. now apply ZeroFace.zero in off as [off _]. }
      intuition lia.
  - split;[apply line_ok;unfold q;lia|intro z;destruct (z<?q);assumption].
Qed.

Lemma bare k D : optimal 0 k D (width 0 k) 1.
Proof.
  destruct (@plain_tree (S k) (S k) 1 (le_n _) (le_n _)) as [a [eq safe]].
  exists a. split;[|exact safe]. intros u wf dep.
  rewrite eq. now apply FlatZero.axes_all.
Qed.

Lemma height_pos h k D : 0<h -> D<=width h k -> SignalCap.cap h k D=height D.
Proof.
  intros pos room. unfold SignalCap.cap,width in *.
  destruct (Nat.eqb_spec h 0);[lia|].
  destruct (Nat.eqb_spec (h+k) 1);lia.
Qed.

Theorem tree h k D : D<=width h k ->
  exists a:machine (RangeTotal.cost h k D),
    DepthTotal.bounded h k D a /\ legal (SignalCap.cap h k D) a.
Proof.
  intros room. unfold RangeTotal.cost. rewrite (proj2 (Nat.leb_le _ _) room),orb_true_r.
  unfold FlatCost.cost. destruct h as [|h];[apply bare|].
  rewrite (@height_pos (S h) k D ltac:(lia) room).
  destruct (Nat.ltb_spec 1 (S h)) as [many|one].
  - destruct k as [|k].
    + apply center;lia.
    + replace (S (width (S h) (S k))) with (S (S h+S (S k))) by (unfold width;lia).
      apply assemble;[assumption|lia|apply mixed].
  - replace h with 0 in * by lia. apply assemble;[assumption|lia|apply single].
Qed.

Theorem upper h k D : D<=width h k ->
  exists a:machine (RangeTotal.cost h k D),
    DepthTotal.bounded h k D a /\
    forall u,WinnerHeight.bounded (SignalCap.cap h k D) (HiddenCount.transcript a u).
Proof.
  intro room. destruct (@tree h k D room) as [a [ok safe]].
  exists a. split;[exact ok|now apply trace].
Qed.

Print Assumptions plain_tree.
Print Assumptions axes_ok.
Print Assumptions lines_ok.
Print Assumptions rays.
Print Assumptions single.
Print Assumptions mixed.
Print Assumptions assemble.
Print Assumptions center.
Print Assumptions bare.
Print Assumptions height_pos.
Print Assumptions tree.
Print Assumptions upper.
