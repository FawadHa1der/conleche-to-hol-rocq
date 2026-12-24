(** The rank U+2 decision has no input promise at all. The origin
    witnesses every lower cut and the batch decides the last one. *)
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
From Joint Require GuardDrop GuardBound GuardCover GuardLimit GuardBudget GuardRaise.
From Joint Require GuardMachine GuardRaised GuardOrigin.

Definition rank h k (E:VEnv) := at_number E (S (S (width h k))).

Lemma reach h k u : vlevel_wf (width h k) u ->
  (rank h k (env (h+k) u (out h k)) <->
    val [] u=0 /\ exists xs, leap u (out h k) (S (width h k)) xs).
Proof.
  intro wf. split.
  - intro yes. split.
    + exact (@GuardOrigin.must_start h k u (rank h k) (or_intror eq_refl) wf yes).
    + unfold rank,env in yes.
      pose proof (@valid_one (h+k) u (out h k) wf
        (proj2 (proj2 (proj2 (formed_all h k [] 0))))) as ok.
      rewrite (rank_exact ok) in yes.
      destruct (yes (S (width h k)) ltac:(lia)) as (n & v & xs & [eq|[]] & cut).
      injection eq as <- <-. now exists xs.
  - intros [zero [ys leap]]. unfold rank,env.
    pose proof (@valid_one (h+k) u (out h k) wf
      (proj2 (proj2 (proj2 (formed_all h k [] 0))))) as ok.
    rewrite (rank_exact ok). intros b small.
    destruct (Nat.eq_dec b (S (width h k))) as [->|ne].
    + exists nameF,(out h k),ys. now split;[left|].
    + exists nameF,(out h k),[]. split;[now left|]. split;[lia|].
      unfold out,WindowWorld.out. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia.
Qed.

Theorem exact h k u : vlevel_wf (width h k) u ->
  (run (GuardOrigin.test h k) u=true <-> rank h k (env (h+k) u (out h k))).
Proof.
  intro wf. rewrite (@reach h k u wf).
  unfold GuardOrigin.test. cbn [run]. rewrite GuardMachine.scanned.
  destruct (Nat.eqb_spec (val [] u) 0) as [zero|positive].
  - rewrite GuardCover.sufficient. intuition discriminate.
  - split.
    + intros [bad|(xs & mem & _ & impossible)];[discriminate|].
      change (S (width h k)<0) in impossible. lia.
    + tauto.
Qed.

Definition solves h k n (a:machine n) := forall u, vlevel_wf (width h k) u ->
  (run a u=true <-> rank h k (env (h+k) u (out h k))).

Theorem optimum h k n : 0<h ->
  ((exists a:machine n, solves h k a) <-> S (S (amount h k))<=n).
Proof.
  intro pos. split.
  - intros [a ok]. exact (@GuardRaised.hidden h k n a (rank h k) pos (or_intror eq_refl) ok).
  - rewrite <-GuardCover.size. intro le. induction le as [|n le [a ok]].
    + exists (GuardOrigin.test h k). intros u wf. now apply exact.
    + exists (query [] (fun _ => a)). exact ok.
Qed.

Print Assumptions reach.
Print Assumptions exact.
Print Assumptions optimum.
