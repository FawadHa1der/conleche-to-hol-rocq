(** A strictly stronger predicate that is strictly cheaper to decide.
    The comparison quantifies over every numerical decision machine,
    including ones that adapt to unbounded natural answers. *)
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

From Joint Require FilterHeavy.


From Joint Require FilterLight FilterTotal PeakStatic PeakStaticTwo PeakStaticCost.
Local Abbreviation numbers := PeakMachine.numbers.
Local Abbreviation solves := PeakLower.solves.

Definition budget h k :=
  if (h=?1) && (k=?0) then 2 else FilterTotal.cost h k.

Theorem decide h k : 0<h -> exists a:machine (budget h k),solves h k (total h k) a.
Proof.
  intro pos. unfold budget. destruct ((h=?1) && (k=?0)) eqn:e.
  - apply andb_true_iff in e as [a b]. apply Nat.eqb_eq in a,b. subst.
    exists PeakStaticCost.first_signal. exact PeakStaticCost.two.
  - now apply FilterTotal.upper.
Qed.

Lemma saving h k : 0<h ->
  budget h k + 2^k <= S (PeakLower.cost h k).
Proof.
  intro pos. pose proof (@PeakCount.gain h k pos).
  unfold budget,FilterTotal.cost,PeakLower.cost. destruct k as [|k].
  - destruct (Nat.eqb_spec h 1);[subst;cbn;lia|]. cbn [andb Nat.pow] in *. lia.
  - rewrite andb_false_r.
    assert (two:2<=2^(S k)) by (change (2^1<=2^(S k));apply Nat.pow_le_mono_r;lia).
    nia.
Qed.

Theorem gap h k n (t:machine n) : 0<h -> solves h k (numbers h k) t ->
  budget h k + 2^k <= n.
Proof.
  intros pos ok. eapply Nat.le_trans;[now apply saving|].
  apply (proj1 (@PeakExact.optimal h k n pos)). now exists t.
Qed.

Theorem strict h k : 0<h ->
  (forall u,vlevel_wf (width h k) u -> total h k u -> numbers h k u) /\
  (exists u,vlevel_wf (width h k) u /\ numbers h k u /\ ~total h k u) /\
  exists a:machine (budget h k),solves h k (total h k) a /\
    forall n (t:machine n),solves h k (numbers h k) t -> budget h k<n.
Proof.
  intro pos. split.
  - intros u wf. unfold total,numbers. rewrite (@PeakSpectrum.total h k u wf),
      (@PeakSpectrum.all h k u wf). tauto.
  - split.
    + destruct (@PeakStatic.infinite h k ltac:(lia)) as (wf & _ & all & _ & no).
      exists (peak (width h k)). auto.
    + destruct (@decide h k pos) as [a ok]. exists a. split;[assumption|].
      intros n t good. pose proof (@gap h k n t pos good).
      pose proof (Nat.pow_nonzero 2 k ltac:(lia)). lia.
Qed.

Print Assumptions decide.
Print Assumptions saving.
Print Assumptions gap.
Print Assumptions strict.
