(** Sharp global ratio for the two exact query counts. *)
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

From Joint Require TripleGap.

Lemma numeric h k : 0<h -> N h k+(h+2)*2^(h-1)=(1+h+k)*2^h*2^k+2.
Proof.
  intro pos. pose proof (@PeakCount.deficit h k pos) as eq.
  unfold width in eq. replace (S (h+k)-1) with (h+k) in eq by lia.
  rewrite Nat.pow_add_r in eq. unfold PeakLower.cost. nia.
Qed.

Lemma multi h k : 1<h -> N h k<2*T h k.
Proof.
  intro many. induction k as [|k ih].
  - pose proof (@numeric h 0 ltac:(lia)) as a.
    pose proof (@TripleGap.exact h 0 ltac:(lia) ltac:(lia)) as b.
    assert (2<=2^(h-1)) by (change (2^1<=2^(h-1));apply Nat.pow_le_mono_r;lia).
    assert (2^h=2*2^(h-1)) by (rewrite <-Nat.pow_succ_r by lia;f_equal;lia).
    cbn [Nat.pow] in a,b. nia.
  - pose proof (@numeric h k ltac:(lia)) as a.
    pose proof (@numeric h (S k) ltac:(lia)) as b.
    pose proof (@TripleGap.exact h k ltac:(lia) ltac:(lia)) as c.
    pose proof (@TripleGap.exact h (S k) ltac:(lia) ltac:(lia)) as d.
    rewrite Nat.pow_succ_r in b,d by lia.
    assert (4<=2^h) by (change (2^2<=2^h);apply Nat.pow_le_mono_r;lia).
    assert (4*2^k<=2^h*2^k) by nia.
    assert ((h+k+3)*4*2^k<=(h+k+3)*2^h*2^k) by nia.
    nia.
Qed.

Lemma single k : 0<k -> N 1 k+1=(k+2)*2*2^k /\ T 1 k=(k+1)*2^k+2.
Proof.
  intro pos. pose proof (@numeric 1 k ltac:(lia)) as a.
  pose proof (@TripleGap.exact 1 k ltac:(lia) ltac:(lia)) as b.
  change (2^1) with 2 in a. change (2^(1-1)) with 1 in a. split;nia.
Qed.

Theorem twice h k : 0<h -> (2*T h k<N h k <-> h=1 /\ 2<=k).
Proof.
  intro pos. destruct (Nat.eq_dec h 1) as [->|ne];[|pose proof (@multi h k ltac:(lia));lia].
  destruct k as [|[|k]].
  - change (2*2<3 <-> 1=1 /\ 2<=0);lia.
  - change (2*6<11 <-> 1=1 /\ 2<=1);lia.
  - pose proof (@single (S (S k)) ltac:(lia)) as [a b].
    assert (4<=2^(S (S k))) by (change (2^2<=2^(S (S k)));apply Nat.pow_le_mono_r;lia).
    nia.
Qed.

Theorem sharp h k : 0<h ->
  82*N h k<=191*T h k /\ (82*N h k=191*T h k <-> h=1 /\ k=4).
Proof.
  intro pos. pose proof (@TripleGap.positive h k pos).
  destruct (Nat.eq_dec h 1) as [->|ne];[|pose proof (@multi h k ltac:(lia));lia].
  destruct (Nat.eq_dec k 0) as [->|ne].
  - change (T 1 0) with 2. change (N 1 0) with 3. lia.
  - pose proof (@single k ltac:(lia)) as [a b].
    destruct (lt_dec k 6).
    + assert (cases:k=1 \/ k=2 \/ k=3 \/ k=4 \/ k=5) by lia.
      destruct cases as [e|[e|[e|[e|e]]]];subst k;cbn [Nat.pow] in a,b;lia.
    + assert (137*2^k<=27*k*2^k) by nia. nia.
Qed.

Print Assumptions numeric.
Print Assumptions multi.
Print Assumptions single.
Print Assumptions twice.
Print Assumptions sharp.
