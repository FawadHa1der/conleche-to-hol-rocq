(** Adaptive query complexity of every numerical rank, and of their
    conjunction, on the fixed public marker output. Both exact depth
    and a depth ceiling yield the same optimum. *)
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

From Joint Require PeakMachine.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.
From Joint Require DepthFloor DepthTotal.

From Joint Require RidgeRank RidgeHigh.
From Joint Require RidgeEasy PeakExact.

Definition high_cost h k D :=
  if RidgeHigh.threshold h k<=?D then S (PeakLower.cost h k)
  else if D=?0 then 0 else 1.

Definition cost h k D r :=
  if r<=?ccut h k then RidgeRank.cost h k D r else high_cost h k D.

Lemma base h k D : RidgeRank.cost h k D 1 = if D=?0 then 0 else 1.
Proof.
  unfold RidgeRank.cost. rewrite orb_false_r, andb_false_r. reflexivity.
Qed.

Lemma shallow h k D r n : 0<h -> ccut h k<r -> D<RidgeHigh.threshold h k ->
  ((exists a:machine n,RidgeRank.solves h k D r a) <-> RidgeRank.cost h k D 1<=n).
Proof.
  intros pos later small. rewrite <-(@RidgeRank.optimal h k D 1 n pos ltac:(lia)).
  split;intros [a ok];exists a;intros u wf cap.
  - rewrite <-(@RidgeEasy.easy h k D u pos small wf cap),
      <-(@RidgeEasy.stable h k r u later wf). now apply ok.
  - rewrite (@RidgeEasy.stable h k r u later wf),
      (@RidgeEasy.easy h k D u pos small wf cap). now apply ok.
Qed.

Lemma deep h k D r n : 0<h -> ccut h k<r -> RidgeHigh.threshold h k<=D ->
  ((exists a:machine n,RidgeRank.solves h k D r a) <-> S (PeakLower.cost h k)<=n).
Proof.
  intros pos later large. split.
  - intros [a ok]. apply (@RidgeHigh.required h k D n a pos large).
    intros u wf cap. rewrite <-(@RidgeEasy.stable h k r u later wf). now apply ok.
  - intro room. destruct (proj2 (@PeakExact.optimal h k n pos) room) as [a ok].
    exists a. intros u wf _. rewrite (@RidgeEasy.stable h k r u later wf),
      <-(@PeakSpectrum.all h k u wf). now apply ok.
Qed.

Theorem optimal h k D r n : 0<h ->
  ((exists a:machine n,RidgeRank.solves h k D r a) <-> cost h k D r<=n).
Proof.
  intro pos. unfold cost. destruct (Nat.leb_spec r (ccut h k)) as [small|later].
  - now apply RidgeRank.optimal.
  - unfold high_cost. destruct (Nat.leb_spec (RidgeHigh.threshold h k) D) as [large|light].
    + now apply deep.
    + rewrite <-(base h k D). now apply shallow.
Qed.

Theorem exact h k D r n : 0<h ->
  ((exists a:machine n,forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> at_number (env (h+k) u (out h k)) r)) <-> cost h k D r<=n).
Proof.
  intro pos. rewrite <-(@optimal h k D r n pos).
  split;intros [a ok];exists a;intros u wf cap.
  - rewrite <-(DepthFloor.pad_run D a u),<-(@RidgeRank.padding h k r D u wf).
    apply ok;[now apply DepthFloor.pad_scoped|now apply DepthFloor.pad_depth].
  - now apply ok;[assumption|lia].
Qed.

Lemma last h k D : cost h k D (S (ccut h k))=high_cost h k D.
Proof. unfold cost. rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)). reflexivity. Qed.

Theorem numbers h k D n : 0<h ->
  ((exists a:machine n,forall u,vlevel_wf (width h k) u -> depth u<=D ->
    (run a u=true <-> PeakMachine.numbers h k u)) <-> high_cost h k D<=n).
Proof.
  intro pos. rewrite <-last,<-(@optimal h k D (S (ccut h k)) n pos).
  split;intros [a ok];exists a;intros u wf cap.
  - change (run a u=true <-> top h k u). rewrite <-(@PeakSpectrum.all h k u wf). now apply ok.
  - unfold PeakMachine.numbers. rewrite (@PeakSpectrum.all h k u wf). now apply ok.
Qed.

Theorem numbers_exact h k D n : 0<h ->
  ((exists a:machine n,forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> PeakMachine.numbers h k u)) <-> high_cost h k D<=n).
Proof.
  intro pos. rewrite <-last,<-(@exact h k D (S (ccut h k)) n pos).
  split;intros [a ok];exists a;intros u wf cap.
  - change (run a u=true <-> top h k u). rewrite <-(@PeakSpectrum.all h k u wf). now apply ok.
  - unfold PeakMachine.numbers. rewrite (@PeakSpectrum.all h k u wf). now apply ok.
Qed.

Print Assumptions base.
Print Assumptions shallow.
Print Assumptions deep.
Print Assumptions optimal.
Print Assumptions exact.
Print Assumptions last.
Print Assumptions numbers.
Print Assumptions numbers_exact.

