(** A single adaptive tree attains both minima in the deep range.
    Its coordinates are bounded on the entire tree. *)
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

From Joint Require DepthTotal WinnerHeight SignalCap RangeTotal.
Local Unset Lia Cache.

From Joint Require Import JointDeepBounds.

From Joint Require JointDeepRows.

Lemma gather_ok h k q n r (finish:(nat->nat)->machine r) :
  1<=q -> (forall f,legal q (finish f)) ->
  legal q (DepthGather.gather h k q n finish).
Proof.
  intro pos. revert finish. induction n as [|i ih];intros finish ok;[apply ok|].
  split;[apply line_ok;lia|]. intro v. apply ih. intro f. apply ok.
Qed.

Lemma decide_ok h k q f m yes : bcut h k<=q -> legal q yes ->
  legal q (@DepthFinish.decide h k q f m yes).
Proof.
  intros le ok. split;[constructor|]. intro z. destruct (z=?0);[|apply ignored].
  destruct (m<=?bcut h k);[exact ok|now apply JointDeepRows.low_ok].
Qed.

Lemma branch_ok h k q (a:machine (S (spare h k))) f :
  S (ccut h k)<=q -> legal q a -> legal q (@DepthFinish.branch h k q a f).
Proof.
  intros cap ok. unfold DepthFinish.branch.
  destruct (DepthGather.first k q f) as [i|].
  - split;[rewrite GuardLimit.point_eq;apply repeat_ok;lia|].
    intro m. apply decide_ok;[lia|now apply JointDeepRows.high_ok].
  - split;[apply line_ok;lia|]. intro m. destruct (m<?q);[|assumption].
    apply decide_ok;[lia|apply ignored].
Qed.

Theorem simultaneous h k D : 0<h -> S (width h k)<=D ->
  exists a:machine (amount h k+2),DepthTotal.bounded h k D a /\ legal (S (S D)) a.
Proof.
  intros pos deep. destruct (@DepthTotal.room h k pos) as [le big].
  set (q:=DepthRay.height h k D).
  assert (hq:q=S (S D)) by (unfold q,DepthRay.height;lia).
  destruct (@JointDeepBounds.widen q (S (spare h k)) _ (check_axes (h+k) stop false)
    ltac:(lia) (@JointDeepBounds.plain q (h+k) false ltac:(lia))) as [axes_test [eq small]].
  replace (amount h k+2) with (k+S (S (spare h k))) by (unfold spare;lia).
  exists (DepthGather.gather h k q k (@DepthFinish.branch h k q axes_test)).
  split.
  - intros u wf dep.
    destruct (DepthGather.gathered h k q k (@DepthFinish.branch h k q axes_test) u)
      as [f [e seen]]. rewrite e. apply DepthFinish.branch_ok;try assumption.
    + exact (@DepthRay.ceiling h k D u wf dep).
    + rewrite eq,(@scan (h+k) 0 stop u False ltac:(intro;cbn;tauto)).
      unfold any_axis,axes. intuition discriminate.
  - rewrite <-hq. apply gather_ok;[lia|]. intro f. apply branch_ok;[lia|exact small].
Qed.

Theorem structural h k D : 0<h -> 1<h+k -> S (width h k)<=D ->
  exists a:machine (RangeTotal.cost h k D),DepthTotal.bounded h k D a /\
    legal (SignalCap.cap h k D) a.
Proof.
  intros pos large deep. unfold RangeTotal.cost,SignalCap.cap.
  rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)),(proj2 (Nat.eqb_neq (h+k) 1) ltac:(lia)),
    (proj2 (Nat.leb_gt D (width h k)) ltac:(lia)).
  now apply simultaneous.
Qed.

Theorem upper h k D : 0<h -> 1<h+k -> S (width h k)<=D ->
  exists a:machine (RangeTotal.cost h k D),DepthTotal.bounded h k D a /\
    forall u,WinnerHeight.bounded (SignalCap.cap h k D) (transcript a u).
Proof.
  intros pos large deep. destruct (@structural h k D pos large deep) as [a [ok small]].
  exists a. exact (conj ok (JointDeepBounds.trace small)).
Qed.

Print Assumptions gather_ok.
Print Assumptions decide_ok.
Print Assumptions branch_ok.
Print Assumptions simultaneous.
Print Assumptions structural.
Print Assumptions upper.
