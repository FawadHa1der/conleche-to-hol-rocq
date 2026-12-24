(** All row coordinates are small even if an impossible price was
    reported for an earlier question. A chosen row uses that reply
    only in a comparison. *)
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

Lemma focus_ok H w i t : 1<=H -> t<=H -> short H (focus w i t).
Proof.
  intros step le. induction w as [|b w ih];[constructor|].
  cbn [focus]. unfold short. apply Forall_app. split;[exact ih|].
  constructor;[destruct b,(length w=?i);lia|constructor].
Qed.

Lemma row_ok H d x : S (S d)<=H -> short H (row d x).
Proof.
  intro cap. unfold row,GuardFocus.probe. rewrite app_nil_r. apply focus_ok;lia.
Qed.

Lemma rows_ok H h k d q f js ts : S (S d)<=H ->
  WinnerHeight.bounded H (DepthRows.rows h k d q f js ts).
Proof.
  intro cap. unfold DepthRows.rows,WinnerHeight.bounded. rewrite !Forall_app. split.
  - apply Forall_forall. intros x mem. apply in_map_iff in mem as [t [<- _]]. now apply row_ok.
  - split;apply Forall_forall;intros x mem;apply in_map_iff in mem as [i [<- _]].
    + now apply row_ok.
    + unfold DepthRows.pick,SideGame.choose. destruct (f i<=?q+2).
      * apply line_ok;lia.
      * now apply row_ok.
Qed.

Lemma fill_ok H n qs f finish : WinnerHeight.bounded H qs ->
  legal H (fill n qs f finish).
Proof.
  revert qs f. induction n as [|n ih];intros [|x xs] f cap;try exact I.
  - apply ignored.
  - inversion cap;subst. split;[assumption|intro;now apply ih].
Qed.

Lemma low_ok H h k q f : bcut h k<=H -> legal H (DepthTest.low h k q f).
Proof.
  intro cap. apply fill_ok,rows_ok. exact cap.
Qed.

Lemma high_ok H h k q f i : S (ccut h k)<=H -> legal H (DepthTest.high h k q f i).
Proof.
  intro cap. unfold DepthTest.high. destruct (f i<=?ccut h k);[apply ignored|].
  apply fill_ok. unfold DepthTest.high_rows. constructor.
  - apply ray_ok;lia.
  - apply rows_ok;lia.
Qed.

Print Assumptions focus_ok.
Print Assumptions row_ok.
Print Assumptions rows_ok.
Print Assumptions fill_ok.
Print Assumptions low_ok.
Print Assumptions high_ok.
