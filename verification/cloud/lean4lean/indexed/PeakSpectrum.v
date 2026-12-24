(** The complete numerical spectrum has only four shapes. Escape
    remains a separate condition even when all numerical ranks hold. *)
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

Section One.
Variables (h k:nat) (u:VLevel).
Hypothesis wf : vlevel_wf (width h k) u.
Let valid := @valid_one (h+k) u (out h k) wf (proj2 (proj2 (proj2 (formed_all h k [] 0)))).

Lemma later n : ccut h k <= n -> hit h k u (ccut h k) -> hit h k u n.
Proof.
  intros ge [xs test]. exists (map (raise (n-ccut h k)) xs).
  pose proof (@leap_raise u (out h k) (ccut h k) xs (n-ccut h k) ltac:(rewrite deep;lia) test) as up.
  now replace (ccut h k + (n-ccut h k)) with n in up by lia.
Qed.

Lemma low n : n<bcut h k -> val [] u=0 -> hit h k u n.
Proof.
  intros lt zero. exists []. split;[lia|]. unfold out,WindowWorld.out.
  cbn [vlevel_eval]. rewrite strat_numeral_eval. lia.
Qed.

Theorem spectrum n :
  at_number (env (h+k) u (out h k)) n <->
  n=0 \/ val [] u=0 /\ (bcut h k<n -> hit h k u (bcut h k)) /\
                     (ccut h k<n -> hit h k u (ccut h k)).
Proof.
  unfold env. rewrite (rank_exact valid). split.
  - intro all. destruct n as [|n];[now left|right].
    split.
    + destruct (proj1 (crosses_hit h k u 0) (all 0 ltac:(lia))) as [xs [off _]].
      pose proof (@GuardLimit.monotone u [] xs ltac:(intros [|i];cbn;lia)). lia.
    + split;intro lt;apply crosses_hit,all,lt.
  - intros [->|[zero [b c]]] j lt;[lia|]. apply crosses_hit.
    destruct (Nat.lt_trichotomy j (bcut h k)) as [small|[->|big]].
    + apply low;assumption.
    + apply b,lt.
    + apply later;[lia|apply c;lia].
Qed.

Theorem all : numerical (env (h+k) u (out h k)) <-> top h k u.
Proof.
  unfold top,env. rewrite (numerical_iff valid),(all_spec valid),(rank_exact valid).
  split;[auto|]. intros first b. destruct (le_dec (ccut h k) b) as [le|lt];[|apply first;lia].
  apply crosses_hit,later;[exact le|]. apply crosses_hit,first;lia.
Qed.

Theorem total : collapsed (env (h+k) u (out h k)) <->
  top h k u /\ escapes (fun _=>u) [(nameF,out h k)].
Proof.
  rewrite <-all. unfold env. rewrite (collapse_exact valid),(numerical_iff valid).
  unfold totalb. now rewrite andb_true_iff,(escape_spec valid).
Qed.

Theorem partial : bcut h k < val (GuardLimit.point h) u ->
  (top h k u <-> GuardRank.rank h k (env (h+k) u (out h k))).
Proof.
  intro heavy. rewrite (@top_iff h k u wf). split;[tauto|].
  intro yes. split;[exact yes|].
  destruct (proj1 (@GuardRank.reach h k u wf) yes) as [_ [xs leap]].
  exists (map (raise 1) xs). apply grow;[|assumption].
  intro full. pose proof (@GuardLimit.monotone u _ _ (@GuardLimit.least h xs full)).
  destruct leap. lia.
Qed.

End One.

Print Assumptions later.
Print Assumptions spectrum.
Print Assumptions all.
Print Assumptions total.
Print Assumptions partial.
