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
Local Abbreviation spare := TripleShort.spare.

Lemma no_free h k u : light h k u -> ~free_line h k k u ->
  (run (last h k) u=true <-> want h k k u).
Proof.
  intros cheap none. rewrite last_ok,first_ok by assumption.
  assert (~free_line h k 0 u) by (intros [i [lt _]];lia). unfold want;tauto.
Qed.

Definition branch h k (b:machine (spare h k)) (f:book) :=
  match find (routeb (width h k) f) (indices k) with
  | None=>b
  | Some i=>TripleShort.finish h k i f
  end.

Lemma branch_ok h k (b:machine (spare h k)) u f :
  0<h -> light h k u -> run b u=run (last h k) u -> read h k (width h k) u f k ->
  (run (@branch h k b f) u=true <-> want h k k u).
Proof.
  intros pos cheap eq logged. unfold branch.
  destruct (find (routeb (width h k) f) (indices k)) as [i|] eqn:searched.
  - apply find_some in searched as [m test]. apply in_seq in m.
    assert (lt:i<k) by lia.
    apply (proj1 (@joint h k _ u f i (Nat.lt_0_succ _) lt logged)) in test.
    rewrite (@TripleShort.finish_ok h k i f u pos lt test logged).
    assert (free_line h k k u) by (exists i;auto). unfold want;tauto.
  - rewrite eq. apply no_free;[assumption|].
    intro free. apply (proj2 (@paths h k (width h k) u f (Nat.lt_0_succ _) logged)) in free.
    rewrite existsb_exists in free. destruct free as [i [m yes]].
    rewrite (find_none _ _ searched i m) in yes. discriminate.
Qed.

Theorem signal h k : 0<h -> 0<k ->
  exists a:machine (amount h k+1),forall u,light h k u ->
    (run a u=true <-> want h k k u).
Proof.
  intros pos out. pose proof (@margin h k pos out).
  destruct (@widen (spare h k) _ (last h k) ltac:(unfold spare;lia)) as [b eq].
  replace (amount h k+1) with (twice k+spare h k) by (rewrite double;unfold spare;lia).
  exists (gather h k (width h k) k (@branch h k b)). intros u cheap.
  destruct (gathered h k (width h k) k (@branch h k b) u) as [f [e logged]].
  rewrite e. apply branch_ok;auto.
Qed.

Theorem light_budget h k : 0<h -> 0<k ->
  exists a:machine (amount h k+2),forall u,vlevel_wf (width h k) u -> light h k u ->
    (run a u=true <-> total h k u).
Proof.
  intros pos out. destruct (@signal h k pos out) as [a ok].
  set (plain:=check_axes (h+k) stop false).
  destruct (@widen (amount h k+1) _ plain ltac:(pose proof (@margin h k pos out);lia)) as [p eq].
  replace (amount h k+2) with (S (amount h k+1)) by lia.
  exists (query (axis (h+k)) (fun z=>if z=?0 then a else p)).
  intros u wf cheap. cbn [run]. destruct (Nat.eqb_spec (val (axis (h+k)) u) 0).
  - rewrite <-(@FilterTotal.light_route h k u wf cheap e). exact (ok u cheap).
  - rewrite eq,<-(@FilterTotal.light_axes h k u wf ltac:(lia)). unfold plain.
    rewrite (@scan (h+k) 0 stop u False ltac:(intro;cbn;tauto)).
    unfold any_axis,axes. intuition discriminate.
Qed.

Print Assumptions no_free.
Print Assumptions branch_ok.
Print Assumptions signal.
Print Assumptions light_budget.
