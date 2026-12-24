(** A structural cap controls all questions on all branches, including
    branches selected by replies impossible at the promised depth. *)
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

Definition short H := Forall (fun x:nat=>x<=H).
Fixpoint legal H n (a:machine n) : Prop :=
  match a with
  | stop _=>True
  | query xs next=>short H xs /\ forall y,legal H (next y)
  end.

Lemma trace H n (a:machine n) : legal H a ->
  forall u,WinnerHeight.bounded H (transcript a u).
Proof.
  induction a as [b|n xs next ih];intros cap u;[constructor|].
  destruct cap as [first rest]. cbn [transcript]. constructor;[exact first|now apply ih].
Qed.

Lemma widen H n r (a:machine r) : r<=n -> legal H a ->
  exists b:machine n,(forall u,run b u=run a u) /\ legal H b.
Proof.
  intros le ok. induction le as [|m le [b [runb cap]]].
  - exists a. split;auto.
  - exists (query [] (fun _=>b)). split;[exact runb|].
    split;[constructor|auto].
Qed.

Lemma repeat_ok H x n : x<=H -> short H (repeat x n).
Proof. intro le. induction n;constructor;auto. Qed.

Lemma axis_ok H i : 1<=H -> short H (axis i).
Proof.
  intro step. unfold axis,spike,short. apply Forall_app.
  split;[apply repeat_ok;lia|constructor;[exact step|constructor]].
Qed.

Lemma ray_ok H h k t : 1<=H -> t<=H -> short H (GuardSignal.ray h k t).
Proof.
  intros step ht. unfold short,GuardSignal.ray. rewrite !Forall_app.
  split;[apply repeat_ok;assumption|].
  split;[apply repeat_ok;lia|constructor;[assumption|constructor]].
Qed.

Lemma line_ok H h k j t : 1<=H -> t<=H -> short H (line h k j t).
Proof.
  intros step ht. unfold line. destruct (j<?k);[|now apply ray_ok].
  unfold short. apply Forall_app. split;[apply repeat_ok;lia|now apply ray_ok].
Qed.

Lemma plain H n seen : 1<=H -> legal H (check_axes n stop seen).
Proof.
  intro step. revert seen. induction n as [|n ih];intro seen;[exact I|].
  split;[now apply axis_ok|intro;apply ih].
Qed.

Lemma ignored H n b : legal H (PeakMachine.ignore n b).
Proof.
  induction n as [|n ih];[exact I|]. split;[constructor|auto].
Qed.

Print Assumptions trace.
Print Assumptions widen.
Print Assumptions repeat_ok.
Print Assumptions axis_ok.
Print Assumptions ray_ok.
Print Assumptions line_ok.
Print Assumptions plain.
Print Assumptions ignored.
