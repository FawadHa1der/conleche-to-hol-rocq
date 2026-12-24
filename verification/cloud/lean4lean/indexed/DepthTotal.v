(** Exact for every sufficiently large known depth. The depth may be
    either an upper bound or the exact successor depth. *)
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

Definition bounded h k D n (a:machine n) :=
  forall u,vlevel_wf (width h k) u -> depth u<=D ->
    (run a u=true <-> total h k u).

Lemma room h k : 0<h -> k<=amount h k /\ h+k<=S (spare h k).
Proof.
  intro pos. unfold spare. destruct k as [|k].
  - unfold amount. destruct (Nat.eq_dec h 1) as [->|ne];[lia|].
    assert (2<=2^(h-1)) by (change (2^1<=2^(h-1));apply Nat.pow_le_mono_r;lia).
    assert (h<=h*2^(h-1)-h) by nia. lia.
  - pose proof (@margin h (S k) pos ltac:(lia));lia.
Qed.

Theorem upper h k D : 0<h ->
  exists a:machine (amount h k+2),bounded h k D a.
Proof.
  intro pos. destruct (@room h k pos) as [le big].
  destruct (@widen (S (spare h k)) _ (check_axes (h+k) stop false) ltac:(lia)) as [axes_test eq].
  replace (amount h k+2) with (k+S (S (spare h k))) by (unfold spare;lia).
  set (q:=DepthRay.height h k D).
  exists (DepthGather.gather h k q k (@DepthFinish.branch h k q axes_test)).
  intros u wf dep.
  destruct (DepthGather.gathered h k q k (@DepthFinish.branch h k q axes_test) u)
    as [f [e seen]]. rewrite e. apply DepthFinish.branch_ok;try assumption.
  - exact (@DepthRay.ceiling h k D u wf dep).
  - rewrite eq,(@scan (h+k) 0 stop u False ltac:(intro;cbn;tauto)).
    unfold any_axis,axes. intuition discriminate.
Qed.

Theorem optimal h k D n : 0<h -> ccut h k<=D ->
  ((exists a:machine n,bounded h k D a) <-> amount h k+2<=n).
Proof.
  intros pos deep. split.
  - intros [a ok]. exact (@DepthFloor.necessary h k D n a pos deep ok).
  - intro le. destruct (@upper h k D pos) as [a ok].
    destruct (@widen n _ a le) as [b eq]. exists b. intros u wf dep.
    rewrite eq. now apply ok.
Qed.

Theorem exact h k D n : 0<h -> ccut h k<=D ->
  ((exists a:machine n,forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u)) <-> amount h k+2<=n).
Proof.
  intros pos deep. rewrite <-(@optimal h k D n pos deep). split;intros [a ok];exists a.
  - exact (proj1 (@DepthFloor.padding h k D n a) ok).
  - exact (proj2 (@DepthFloor.padding h k D n a) ok).
Qed.

(** Allowing the strategy to depend on the ceiling matters even
    when the ceiling may be arbitrarily large. *)
Theorem uniformity h k : 0<h -> 1<h+k ->
  (forall D,exists a:machine (amount h k+2),bounded h k D a) /\
  ~(exists a:machine (amount h k+2),forall D,ccut h k<=D -> bounded h k D a).
Proof.
  intros pos many. split;[intro D;now apply upper|].
  intros [a all]. assert (ok:solves h k (total h k) a).
  { intros u wf. exact (all (Nat.max (ccut h k) (depth u))
      (Nat.le_max_l _ _) u wf (Nat.le_max_r _ _)). }
  pose proof (@LastTotal.necessary h k _ a pos many ok). lia.
Qed.

Print Assumptions uniformity.
Print Assumptions room.
Print Assumptions upper.
Print Assumptions optimal.
Print Assumptions exact.
