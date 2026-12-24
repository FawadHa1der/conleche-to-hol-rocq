(** Exact price of each numerical rank up through U+2, for every
    depth ceiling. Depth zero and rank zero are constant decisions.
    The first expensive case requires both the full rank U+2 and
    successor budget at least U+1. *)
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

From Joint Require Import RidgeGate.

From Joint Require Import RidgeWorld.

From Joint Require Import RidgeWitness.

From Joint Require RidgeLower.

From Joint Require DepthSmall FilterLight RidgeTotal.

Definition solves h k D r n (a:machine n) :=
  forall u, vlevel_wf (width h k) u -> depth u<=D ->
    (run a u=true <-> at_number (env (h+k) u (out h k)) r).

Definition cost h k D r :=
  if (D=?0) || (r=?0) then 0 else
  if (bcut h k<=?D) && (ccut h k<=?r) then amount h k+2 else 1.

Lemma easy h k D r u : r<=ccut h k -> (D<bcut h k \/ r<ccut h k) ->
  vlevel_wf (width h k) u -> depth u<=D ->
  (at_number (env (h+k) u (out h k)) r <-> r=0 \/ val [] u=0).
Proof.
  intros small one wf cap. rewrite (@PeakSpectrum.spectrum h k u wf).
  assert (bcut h k<r -> hit h k u (bcut h k)).
  { intro lt. exists (GuardLimit.point h). split;[|apply GuardLimit.high].
    pose proof (@DepthSmall.bases h k u wf k (le_n _)) as bound.
    rewrite SignalRoute.top_base in bound. lia. }
  intuition lia.
Qed.

Lemma free h k D r u : r<=ccut h k -> (D=0 \/ r=0) ->
  vlevel_wf (width h k) u -> depth u<=D ->
  at_number (env (h+k) u (out h k)) r.
Proof.
  intros small zero wf cap. apply (@easy h k D r u small ltac:(lia) wf cap).
  assert (empty:forall i,i<width h k -> nth i (@nil nat) 0<=0).
  { intros i _. now rewrite nth_overflow by (cbn;lia). }
  pose proof (@SignalRoute.upper (width h k) u [] 0 wf empty). lia.
Qed.

Lemma one h k D r n : r<=ccut h k -> (D<bcut h k \/ r<ccut h k) ->
  0<D -> 0<r -> ((exists a:machine n,solves h k D r a) <-> 1<=n).
Proof.
  intros small light pd pr. split.
  - intros [a ok]. destruct n;[|lia]. exfalso.
    assert (off:run a VLZero=true).
    { apply (@ok VLZero I (Nat.le_0_l _)).
      apply (@easy h k D r VLZero small light I (Nat.le_0_l _)). now right. }
    rewrite (@GuardBudget.constant 0 a VLZero (VLSucc VLZero) eq_refl) in off.
    assert (cap:depth (VLSucc VLZero)<=D) by (cbn;lia).
    apply (@ok (VLSucc VLZero) I cap) in off. apply (@easy h k D r (VLSucc VLZero) small light I cap) in off.
    cbn [vlevel_eval] in off. lia.
  - intro le. set (z:=query [] (fun x=>stop (x=?0))).
    destruct (@FilterLight.widen n 1 z le) as [a eq]. exists a.
    intros u wf cap. rewrite eq,(@easy h k D r u small light wf cap).
    cbn [z run]. rewrite Nat.eqb_eq. lia.
Qed.

Lemma hard h k D n : 0<h -> bcut h k<=D ->
  ((exists a:machine n,solves h k D (ccut h k) a) <-> amount h k+2<=n).
Proof.
  intros pos room. split.
  - intros [a ok]. exact (@RidgeLower.lower h k D n a (GuardRank.rank h k)
      pos room (or_intror eq_refl) ok).
  - intro le. destruct (proj2 (@GuardRank.optimum h k n pos) ltac:(lia)) as [a ok].
    exists a. intros u wf _. exact (ok u wf).
Qed.

Theorem optimal h k D r n : 0<h -> r<=ccut h k ->
  ((exists a:machine n,solves h k D r a) <-> cost h k D r<=n).
Proof.
  intros pos small. unfold cost. destruct ((D=?0) || (r=?0)) eqn:z.
  - rewrite orb_true_iff,!Nat.eqb_eq in z. split;[intros;lia|].
    intro. exists (PeakMachine.ignore n true). intros u wf cap.
    rewrite PeakMachine.ignored. split;[intro;exact (@free h k D r u small z wf cap)|auto].
  - rewrite orb_false_iff,!Nat.eqb_neq in z.
    destruct ((bcut h k<=?D) && (ccut h k<=?r)) eqn:big.
    + rewrite andb_true_iff,!Nat.leb_le in big. replace r with (ccut h k) by lia.
      apply hard;tauto.
    + rewrite andb_false_iff,!Nat.leb_gt in big. apply one;lia.
Qed.

Lemma padding h k r D u : vlevel_wf (width h k) u ->
  (at_number (env (h+k) (DepthFloor.pad D u) (out h k)) r <->
   at_number (env (h+k) u (out h k)) r).
Proof.
  intro wf. rewrite (@PeakSpectrum.spectrum h k _ (DepthFloor.pad_scoped D wf) r),
    (@PeakSpectrum.spectrum h k u wf r). unfold hit,leap. setoid_rewrite DepthFloor.pad_eval.
  reflexivity.
Qed.

Theorem exact h k D r n : 0<h -> r<=ccut h k ->
  ((exists a:machine n,forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> at_number (env (h+k) u (out h k)) r)) <-> cost h k D r<=n).
Proof.
  intros pos small. rewrite <-(@optimal h k D r n pos small).
  split;intros [a ok];exists a;intros u wf cap.
  - rewrite <-(DepthFloor.pad_run D a u),<-(@padding h k r D u wf).
    apply ok;[now apply DepthFloor.pad_scoped|now apply DepthFloor.pad_depth].
  - now apply ok;[assumption|lia].
Qed.

Print Assumptions padding.
Print Assumptions exact.
Print Assumptions easy.
Print Assumptions free.
Print Assumptions one.
Print Assumptions hard.
Print Assumptions optimal.
