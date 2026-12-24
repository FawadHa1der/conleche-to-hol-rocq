(** In the shallow regime a free line pays both cuts. At the
    next depth it still pays the upper cut. *)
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

From Joint Require PeakMachine PeakInterpolate PeakSpecial.

From Joint Require PeakStep PeakDecision.
From Joint Require PeakSplit PeakExact.
From Joint Require Import SignalRoute.

From Joint Require FilterCount.

From Joint Require FilterBudget.
Import SignalRouteFast.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation total := PeakMachine.total.

From Joint Require Import FilterHit.

From Joint Require FilterLight FilterHeavy FilterTotal LastTotal.
From Joint Require SideGame.

From Joint Require Import TripleRow.

From Joint Require Import TripleShape.

From Joint Require Import TriplePack.
From Joint Require FilterReuse.

From Joint Require Import TripleRead.

From Joint Require Import TripleAsk.
Local Abbreviation oracle := FilterReuse.oracle.

From Joint Require Import TripleFill.

From Joint Require Import TripleAxis.

From Joint Require TripleHeavy TripleShort.
From Joint Require Import FilterLight.

From Joint Require TripleLight PeakStatic PeakStaticTwo PeakStaticCost.
Local Abbreviation solves := PeakLower.solves.

From Joint Require TripleTotal.

From Joint Require DepthRay.

From Joint Require DepthGather DepthRows.

From Joint Require DepthTest.
Local Abbreviation spare := DepthTest.spare.

From Joint Require DepthFloor DepthFinish.

From Joint Require DepthTotal.

Lemma bases h k u : vlevel_wf (width h k) u ->
  forall j,j<=k -> val (line h k j 0) u<=S (depth u).
Proof.
  intros wf j lt. apply (@SignalRoute.upper (width h k) u _ 1 wf).
  intros i small. destruct (Nat.eq_dec j k) as [->|ne].
  - rewrite SignalRoute.last,GuardSignal.blocks.
    destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));lia.
  - rewrite side by lia. destruct (Nat.eqb_spec i (h+j)),(Nat.eqb_spec i (h+k));lia.
Qed.

Lemma pay h k n u : vlevel_wf (width h k) u -> depth u<n ->
  axes h k u \/ routes h k u -> hit h k u n.
Proof.
  intros wf small [ax|[j [lt free]]];[now apply axis_hit|].
  apply (@route_hit h k u n j free). pose proof (@bases h k u wf j lt);lia.
Qed.

Theorem boundary h k u : vlevel_wf (width h k) u -> depth u<=bcut h k ->
  (total h k u <-> val [] u=0 /\ hit h k u (bcut h k) /\ (axes h k u \/ routes h k u)).
Proof.
  intros wf small. rewrite classify by assumption.
  pose proof (@pay h k (ccut h k) u wf ltac:(lia)). tauto.
Qed.

Theorem shallow h k u : vlevel_wf (width h k) u -> depth u<=width h k ->
  (total h k u <-> val [] u=0 /\ (axes h k u \/ routes h k u)).
Proof.
  intros wf small. rewrite boundary by (auto;lia).
  pose proof (@pay h k (bcut h k) u wf ltac:(lia)). tauto.
Qed.

Theorem linear h k :
  exists a:machine (S (width h k)), DepthTotal.bounded h k (width h k) a.
Proof.
  set (plain:=check_axes (h+k) stop false).
  destruct (@widen (h+S k) _ plain ltac:(lia)) as [p eq].
  replace (S (width h k)) with (S (h+S k)) by (unfold width;lia).
  exists (query (axis (h+k)) (fun z=>if z=?0
    then check_axes h (lines h k (bcut h k) (S k)) false else p)).
  intros u wf small. cbn [run]. destruct (Nat.eqb_spec (val (axis (h+k)) u) 0) as [zero|on].
  - rewrite (@shallow h k u wf small),(@signal_off h k u zero).
    assert (off:val [] u=0) by (now apply ZeroFace.zero in zero as [zero _]).
    assert (cap:forall j,j<=k -> val (line h k j 0) u<=bcut h k).
    { intros j lt. pose proof (@bases h k u wf j lt);lia. }
    rewrite (@scan h (S k) (lines h k (bcut h k) (S k)) u (free_line h k (S k) u)
      (@FilterHeavy.rays h k _ u cap _ (le_n _))). intuition discriminate.
  - rewrite eq,<-(@FilterTotal.light_axes h k u wf ltac:(lia)). unfold plain.
    rewrite (@scan (h+k) 0 stop u False ltac:(intro;cbn;tauto)).
    unfold any_axis,axes. intuition discriminate.
Qed.

Print Assumptions bases.
Print Assumptions pay.
Print Assumptions boundary.
Print Assumptions shallow.
Print Assumptions linear.
