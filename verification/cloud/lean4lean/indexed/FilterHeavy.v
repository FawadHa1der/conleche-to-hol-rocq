(** Collect the remaining ordinary low probes, keeping the first
    marker reading. No fresh ceiling or singleton queries are needed. *)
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

From Joint Require Import FilterReuse.


Fixpoint collect (xs:list (list nat)) {n} (finish:oracle -> machine n)
  (f:oracle) : machine (length xs+n) :=
  match xs with
  | []=>finish f
  | x::rest=>query x (fun z=>collect rest finish
      (fun y=>if list_eq_dec Nat.eq_dec y x then z else f y))
  end.

Lemma collected xs n (finish:oracle -> machine n) f u : exists g,
  run (collect xs finish f) u=run (finish g) u /\
  (forall x,In x xs \/ f x=val x u -> g x=val x u).
Proof.
  revert f. induction xs as [|x xs ih];intro f;[exists f;cbn;tauto|].
  cbn [collect run]. destruct (ih (fun y=>if list_eq_dec Nat.eq_dec y x then val x u else f y))
    as [g [eq ok]]. exists g. split;[assumption|]. intros y mem. apply ok.
  destruct (list_eq_dec Nat.eq_dec y x);subst;cbn in mem;intuition congruence.
Qed.

Lemma rays h k m u : (forall j,j<=k -> val (line h k j 0) u<=m) ->
  forall n,n<=S k -> forall seen,run (lines h k m n seen) u=true <->
    seen=true \/ free_line h k n u.
Proof.
  intros bound n. unfold free_line. induction n as [|i ih];intros le seen.
  - cbn [lines run]. split;[auto|intros [yes|[j [lt _]]];[assumption|lia]].
  - cbn [lines run]. rewrite ih,orb_true_iff,Nat.leb_le by lia.
    pose proof (@ray_test h k i u (S m) ltac:(specialize (bound i ltac:(lia));lia)) as test.
    split.
    + intros [[yes|hit]|[j [small free]]];[auto|right;exists i|right;exists j];
        split;[lia|apply test;lia|lia|assumption].
    + intros [yes|[j [small free]]];[auto|].
      destruct (Nat.eq_dec j i) as [->|ne];[left;right;apply test in free;lia|right;exists j;split;[lia|assumption]].
Qed.

Definition end_test h k f :=
  if FilterReuse.free h k f then PeakMachine.ignore (S (S k)) true
  else if passes h k f then query [] (fun z=>
    if z=?0 then lines h k (FilterReuse.high h k f) (S k) false
    else PeakMachine.ignore (S k) false)
  else PeakMachine.ignore (S (S k)) false.

Lemma end_ok h k f u : 0<h -> vlevel_wf (width h k) u ->
  bcut h k<val (point h) u -> agrees h k u f ->
  (run (end_test h k f) u=true <-> total h k u).
Proof.
  intros pos wf heavy same. unfold end_test.
  pose proof (@precost h k u f pos same).
  destruct (FilterReuse.free h k f) eqn:e.
  - rewrite PeakMachine.ignored. split;[intro;apply free_axis;tauto|auto].
  - unfold total. rewrite (@PeakSpectrum.total h k u wf),(@PeakSpectrum.partial h k u wf heavy),
      (@GuardRank.reach h k u wf).
    pose proof (@low_test h k u f same) as test. unfold hit in test.
    destruct (passes h k f) eqn:t.
    + cbn [run]. destruct (Nat.eqb_spec (val [] u) 0) as [zero|ne].
      * rewrite (@SignalRoute.exact h k u wf zero),
          (@rays h k _ u (@FilterReuse.cap h k u f pos same) _ (le_n _)).
        assert (equiv:free_line h k (S k) u <-> routes h k u).
        { unfold free_line,routes. split;intros [j [lt on]];exists j;split;auto;lia. }
        intuition discriminate.
      * rewrite PeakMachine.ignored. intuition discriminate.
    + rewrite PeakMachine.ignored. intuition discriminate.
Qed.

Theorem heavy h k : 0<h ->
  exists a:nat -> machine (amount h k+k+2), forall u, vlevel_wf (width h k) u ->
  bcut h k<val (point h) u ->
  (run (a (val (point h) u)) u=true <-> total h k u).
Proof.
  intro pos. set (qs:=map (GuardCover.readout h k) (MarkerCount.tickets h k)).
  assert (len:length qs=amount h k).
  { unfold qs. now rewrite length_map,MarkerCount.count. }
  replace (amount h k+k+2) with (length qs+S (S k)) by lia.
  exists (fun m=>collect qs (end_test h k) (fun _=>m)).
  intros u wf high. destruct (collected qs (end_test h k) (fun _=>val (point h) u) u)
    as [g [eq good]]. rewrite eq. apply end_ok;try assumption.
  intros x [<-|mem];apply good;auto.
Qed.

Print Assumptions collected.
Print Assumptions rays.
Print Assumptions end_ok.
Print Assumptions heavy.
