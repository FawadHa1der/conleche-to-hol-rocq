(** With a cheap marker point, look for an outside route first.
    As soon as one is free, the restricted high-cut procedure is
    decisive even if there is also an undiscovered free axis. *)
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


Definition light h k u := val (point h) u<=bcut h k.
Definition last h k := check_axes h
  (fun seen=>query (line h k k (ccut h k)) (fun z=>stop (seen || (z<=?bcut h k)))) false.

Lemma last_ok h k u : light h k u ->
  (run (last h k) u=true <-> any_axis h u \/ route h k k u).
Proof.
  intro cheap. unfold last.
  set (f:=fun seen=>query (line h k k (ccut h k)) (fun z=>stop (seen || (z<=?bcut h k)))).
  assert (ok:forall seen,run (f seen) u=true <-> seen=true \/ route h k k u).
  { intro seen. unfold f. cbn [run]. rewrite orb_true_iff,Nat.leb_le.
    rewrite (@ray_test h k k u (ccut h k) ltac:(rewrite top_base;unfold light in cheap;lia)).
    intuition lia. }
  rewrite (@scan h _ f u _ ok). intuition discriminate.
Qed.

Lemma widen n r (a:machine r) : r<=n -> exists b:machine n,forall u,run b u=run a u.
Proof.
  induction 1 as [|m le [b ok]];[exists a;auto|].
  exists (query [] (fun _=>b)). exact ok.
Qed.

Lemma budget h k : 0<h -> 0<k -> h+1<=amount h k.
Proof.
  intros pos out. unfold amount,WindowExactCount.charge. cbv zeta.
  assert (win:1<=choices k).
  { unfold choices. assert (2^1<=2^k) by (apply Nat.pow_le_mono_r;lia). cbn in H;lia. }
  assert (one:1<=choices h).
  { unfold choices. assert (2^1<=2^h) by (apply Nat.pow_le_mono_r;lia). cbn in H;lia. }
  destruct (Nat.eq_dec h 1) as [->|ne];[nia|].
  assert (2<=2^(h-1)) by (change (2^1<=2^(h-1));apply Nat.pow_le_mono_r;lia).
  assert (1<=choices h*choices k) by nia.
  assert (h<=h*2^(h-1)-h) by nia. lia.
Qed.

Definition want h k n u :=
  (any_axis h u \/ route h k k u \/ free_line h k n u) /\ hit h k u (ccut h k).

Lemma first_ok h k u : light h k u ->
  (any_axis h u \/ route h k k u <-> want h k 0 u).
Proof.
  intro cheap. unfold want,free_line. split.
  - intros [ax|line_free];split;try tauto.
    + apply axis_hit. destruct ax as [i [lt off]]. exists i. split;[lia|assumption].
    + apply (@route_hit h k u _ k line_free). rewrite top_base. unfold light in cheap;lia.
  - intros [[yes|[yes|[j [lt _]]]] _];auto;lia.
Qed.

Theorem search h k n : 0<h -> 0<k -> n<=k ->
  exists a:nat->machine (n+amount h k),forall u,light h k u ->
    (run (a (ceiling h k u)) u=true <-> want h k n u).
Proof.
  intros pos out. induction n as [|n ih];intro le.
  - destruct (@widen _ _ (last h k) (@budget h k pos out)) as [b eq].
    exists (fun _=>b). intros u cheap. rewrite eq,last_ok,first_ok by assumption. reflexivity.
  - destruct (ih ltac:(lia)) as [a ok].
    destruct (@side_test h k n pos ltac:(lia)) as [side on].
    destruct (@widen (n+amount h k) _ side ltac:(lia)) as [b eq].
    exists (fun m=>query (line h k n (S m)) (fun z=>if z<=?m then b else a m)).
    intros u cheap. cbn [run].
    pose proof (@ray_test h k n u (S (ceiling h k u))
      ltac:(pose proof (bound h k u n);lia)) as test.
    destruct (Nat.leb_spec (val (line h k n (S (ceiling h k u))) u) (ceiling h k u)).
    + assert (free:route h k n u) by (apply test;lia).
      rewrite eq,on by assumption. unfold want. split;[intro;split;[right;right;exists n;split;auto|auto]|tauto].
    + rewrite ok by assumption. unfold want,free_line.
      assert (none:~route h k n u) by (intro yes;apply test in yes;lia).
      assert (same:(exists i,i<S n /\ route h k i u)<->exists i,i<n /\ route h k i u).
      { split;intros [i [lt yes]];exists i;split;auto.
        - destruct (Nat.eq_dec i n);[congruence|lia].
      }
      now rewrite same.
Qed.

Print Assumptions last_ok.
Print Assumptions budget.
Print Assumptions first_ok.
Print Assumptions search.
