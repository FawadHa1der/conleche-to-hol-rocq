(** Replace the last adaptive decision by one batch. The origin
    test and the selected winner test are asked simultaneously.
    When the origin fails, the remaining replies are ignored. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import HiddenModel WindowCount SignalRoute SignalRouteFast
  TriplePack JointDeepBounds PhaseDeepList.
From Joint Require DepthGather DepthRows DepthFinish DepthTest DepthRay DepthTotal
  PeakMachine PeakStatic GuardLimit WinnerHeight JointDeepRows FilterLight.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation spare := DepthTest.spare.
Local Abbreviation bounded := WinnerHeight.bounded.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation ccut h k := (S (S (width h k))).
Local Abbreviation point := GuardLimit.point.
Local Abbreviation val := vlevel_eval.

Definition yes : batch := ([],fun _=>true).
Definition high h k q f i :=
  if f i<=?ccut h k then yes
  else check (width h k) (DepthTest.high_rows h k q f i).

Lemma high_fit h k q f i : 0<h -> S (ccut h k)<=q -> i<k ->
  ready q (spare h k) (high h k q f i).
Proof.
  intros pos big lt. unfold high. destruct (f i<=?ccut h k).
  - split;[apply Nat.le_0_l|constructor].
  - split;[apply DepthTest.fits_high;assumption|].
    cbn [check fst DepthTest.high_rows]. constructor.
    + apply ray_ok;lia.
    + apply JointDeepRows.rows_ok;lia.
Qed.

Lemma high_read h k q f i u : 0<h -> i<k ->
  (ask (high h k q f i) u <-> run (DepthTest.high h k q f i) u=true).
Proof.
  intros pos lt. unfold high,DepthTest.high. destruct (f i<=?ccut h k).
  - rewrite PeakMachine.ignored. reflexivity.
  - apply check_ok,DepthTest.fits_high;assumption.
Qed.

Definition gate (B:batch) : batch :=
  ([]::fst B,fun rs=>match rs with []=>false | z::rest=>(z=?0) && snd B rest end).
Definition decide h k q f m (B:batch) :=
  gate (if m<=?bcut h k then B else low h k q f).

Lemma decide_fit h k q f m B : 0<h -> bcut h k<=q -> ready q (spare h k) B ->
  ready q (S (spare h k)) (decide h k q f m B).
Proof.
  intros pos big ok.
  assert (bound:ready q (spare h k) (if m<=?bcut h k then B else low h k q f)).
  { destruct (m<=?bcut h k);[exact ok|now apply low_fit]. }
  destruct bound as [le ht]. split.
  - cbn [decide gate fst length]. lia.
  - constructor;[constructor|assumption].
Qed.

Lemma decide_read h k q f m u B a : 0<h -> (ask B u <-> run a u=true) ->
  (ask (decide h k q f m B) u <-> run (@DepthFinish.decide h k q f m a) u=true).
Proof.
  intros pos ok.
  unfold ask,decide,gate,DepthFinish.decide.
  cbn [fst snd run PeakStatic.answer map].
  destruct (val [] u=?0);cbn [andb].
  - destruct (m<=?bcut h k);[exact ok|now apply low_read].
  - rewrite PeakMachine.ignored. reflexivity.
Qed.

Definition probe h k q f :=
  match DepthGather.first k q f with Some _=>point h | None=>line h k k q end.
Definition finish h k q f m :=
  match DepthGather.first k q f with
  | Some i=>decide h k q f m (high h k q f i)
  | None=>if m<?q then decide h k q f m yes else axes_list h k
  end.

Lemma probe_fit h k q f : 1<=q -> short q (probe h k q f).
Proof.
  intro big. unfold probe. destruct (DepthGather.first k q f).
  - rewrite GuardLimit.point_eq. apply repeat_ok;assumption.
  - apply line_ok;lia.
Qed.

Lemma finish_fit h k q f m : 0<h -> S (ccut h k)<=q ->
  ready q (S (spare h k)) (finish h k q f m).
Proof.
  intros pos big. unfold finish. destruct (DepthGather.first k q f) as [i|] eqn:seen.
  - apply decide_fit;[assumption|lia|]. apply high_fit;[assumption|assumption|].
    apply find_some in seen as [idx _]. apply in_seq in idx. lia.
  - destruct (m<?q).
    + apply decide_fit;[assumption|lia|]. split;[apply Nat.le_0_l|constructor].
    + apply axes_fit;lia.
Qed.

Theorem finish_ok h k q f u : 0<h -> vlevel_wf (width h k) u ->
  DepthRay.safe h k q u -> DepthRows.known h k q u f ->
  (ask (finish h k q f (val (probe h k q f) u)) u <-> PeakMachine.total h k u).
Proof.
  intros pos wf safe same.
  destruct (@FilterLight.widen (S (spare h k)) _ (check_axes (h+k) stop false)
    ltac:(rewrite Nat.add_0_r;exact (proj2 (@DepthTotal.room h k pos)))) as [a eq].
  assert (ax:run a u=true <-> axes h k u).
  { rewrite eq,(@scan (h+k) 0 stop u False ltac:(intro;cbn;tauto)).
    unfold any_axis,axes. intuition discriminate. }
  rewrite <-(@DepthFinish.branch_ok h k q u f a pos wf safe same ax).
  unfold finish,probe,DepthFinish.branch. destruct (DepthGather.first k q f) as [i|] eqn:seen.
  - apply find_some in seen as [idx _]. apply in_seq in idx.
    cbn [run]. apply decide_read;[assumption|apply high_read;lia].
  - cbn [run]. destruct (val (line h k k q) u<?q).
    + apply decide_read;[assumption|]. rewrite PeakMachine.ignored. reflexivity.
    + rewrite ax. apply axes_read.
Qed.

Print Assumptions high_fit.
Print Assumptions high_read.
Print Assumptions decide_fit.
Print Assumptions decide_read.
Print Assumptions probe_fit.
Print Assumptions finish_fit.
Print Assumptions finish_ok.
