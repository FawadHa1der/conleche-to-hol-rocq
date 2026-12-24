(** Numerical and total optima separate most at different splits.
    N and T are exact query counts, not estimates of running time. *)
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

From Joint Require TripleLight PeakStatic PeakStaticTwo PeakStaticCost.
Local Abbreviation solves := PeakLower.solves.

From Joint Require TripleTotal.
Local Abbreviation T := TripleTotal.cost.
Local Abbreviation N h k := (S (PeakLower.cost h k)).

Definition gap h k := N h k-T h k.

Lemma exact h k : 0<h -> 1<h+k ->
  N h k + (2+h)=T h k+(1+h+h+k)*2^k.
Proof.
  intros pos many. pose proof (@PeakCount.gain h k pos).
  unfold T,PeakLower.cost. destruct (Nat.eqb_spec (h+k) 1);lia.
Qed.

Lemma positive h k : 0<h -> T h k<N h k.
Proof.
  intro pos. destruct (Nat.eq_dec (h+k) 1).
  - replace h with 1 by lia. replace k with 0 by lia. change (2<3);lia.
  - pose proof (@exact h k pos ltac:(lia)).
    assert (1<=2^k) by (change (2^0<=2^k);apply Nat.pow_le_mono_r;lia).
    nia.
Qed.

Theorem split h k : 0<h ->
  gap h (S k) = gap (S h) k + (2*h+k+1)*2^k + 1.
Proof.
  intro pos. pose proof (@exact h (S k) pos ltac:(lia)) as a.
  pose proof (@exact (S h) k ltac:(lia) ltac:(lia)) as b.
  pose proof (@positive h (S k) pos). pose proof (@positive (S h) k ltac:(lia)).
  unfold gap. rewrite Nat.pow_succ_r in a by lia. nia.
Qed.

Theorem largest h k r : 1<h -> h+k=1+r -> gap h k<gap 1 r.
Proof.
  revert k. induction h as [|h ih];intros k pos eq;[lia|].
  pose proof (@split h k ltac:(lia)).
  destruct (Nat.eq_dec h 1) as [->|ne].
  - replace r with (S k) by lia. lia.
  - specialize (ih (S k) ltac:(lia) ltac:(lia)). lia.
Qed.

Definition best l r :=
  0<l /\ forall h k,0<h -> h+k=l+r -> h<>l -> T h k<T l r.

Lemma lift l r : MarkerSplit.best l r -> best l r.
Proof.
  intros [pos cmp]. split;[assumption|]. intros h k ok eq ne.
  specialize (cmp h k ok eq ne). unfold T. rewrite eq. destruct (Nat.eqb_spec (l+r) 1);lia.
Qed.

Theorem even d : if d <? 8 then best (S d) d else best (S (S d)) (d-1).
Proof. pose proof (MarkerSplit.best_even d). destruct (d <? 8);now apply lift. Qed.

Theorem odd d : if d <? 1 then best (S d) (S d) else best (S (S d)) d.
Proof. pose proof (MarkerSplit.best_odd d). destruct (d <? 1);now apply lift. Qed.

Print Assumptions exact.
Print Assumptions positive.
Print Assumptions split.
Print Assumptions largest.
Print Assumptions even.
Print Assumptions odd.
