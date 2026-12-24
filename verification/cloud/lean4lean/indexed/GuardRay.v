(** The pointwise cap can be replaced by one scalar promise. It is
    needed only on levels that vanish at the origin. *)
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
From Joint Require GuardSignal GuardRaised GuardOrigin GuardRank.

Definition cut h k := S (S (width h k)).
Definition light h k u := val (GuardSignal.ray h k (S (cut h k))) u <= cut h k.

Definition allowed h k u := vlevel_wf (width h k) u /\ (val [] u=0 -> light h k u).

Lemma enough h k u : GuardRaised.fits h k u -> allowed h k u.
Proof.
  intros [wf le]. split;[exact wf|]. intro zero. unfold light.
  eapply Nat.le_trans;[apply le,zero|apply GuardSignal.ray_cap].
Qed.

Lemma quiet h k t : GuardSignal.quiet h k (GuardSignal.ray h k t).
Proof.
  intros i hi ne. rewrite GuardSignal.blocks.
  destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));lia.
Qed.

Lemma escape h k u t : light h k u ->
  val (GuardSignal.ray h k t) u<=cut h k /\ t<=val (GuardSignal.ray h k t) (out h k).
Proof.
  unfold light. intro low. split.
  - rewrite (@GuardSignal.silent h k u (S (cut h k)) ltac:(lia)
      _ _ (@quiet h k t) (@quiet h k (S (cut h k)))).
    + exact low.
    + intros i lt. rewrite !GuardSignal.blocks,(proj2 (Nat.ltb_lt i h) lt). reflexivity.
  - set (xs:=GuardSignal.ray h k t).
    assert (full : code h xs=repeat true h).
    { apply GuardLimit.full. intros i lt. unfold xs. rewrite GuardSignal.blocks.
      destruct (Nat.ltb_spec i h);lia. }
    pose proof (proj1 (proj1 (SupportWeight.signal h xs (VLParam (h+k))) full)) as hi.
    assert (last : val xs (VLParam (h+k))=t).
    { unfold xs. cbn [vlevel_eval]. rewrite GuardSignal.blocks,Nat.eqb_refl.
      destruct (Nat.ltb_spec (h+k) h);lia. }
    unfold out,WindowWorld.out. cbn [vlevel_eval]. rewrite last in hi. lia.
Qed.

Theorem equivalent h k u : allowed h k u ->
  (GuardRank.rank h k (env (h+k) u (out h k)) <-> collapsed (env (h+k) u (out h k))).
Proof.
  intros [wf cap].
  pose proof (@valid_one (h+k) u (out h k) wf
    (proj2 (proj2 (proj2 (formed_all h k [] 0))))) as ok.
  split.
  - intro yes. pose proof (proj1 (@GuardRank.reach h k u wf) yes) as [zero _].
    specialize (cap zero). unfold GuardRank.rank,env in *.
    rewrite (rank_exact ok) in yes.
    rewrite (collapse_exact ok). unfold totalb.
    rewrite andb_true_iff,(all_spec ok),(escape_spec ok). split.
    + intro b. destruct (lt_dec b (cut h k)) as [small|large];[now apply yes|].
      exists nameF,(out h k),(GuardSignal.ray h k (S b)). split;[now left|].
      pose proof (@escape h k u (S b) cap). split;lia.
    + pose (t:=S (cut h k + depth (out h k))).
      exists nameF,(out h k),(GuardSignal.ray h k t). split;[now left|].
      pose proof (@escape h k u t cap). unfold gap. unfold t in *. lia.
  - unfold GuardRank.rank,env. rewrite (rank_exact ok),(collapse_exact ok).
    unfold totalb. rewrite andb_true_iff,(all_spec ok). intros [yes _] b _. apply yes.
Qed.

Definition solves h k n (a:machine n) := forall u, allowed h k u ->
  (run a u=true <-> collapsed (env (h+k) u (out h k))).

Theorem optimum h k n : 0<h ->
  ((exists a:machine n, solves h k a) <-> S (S (amount h k))<=n).
Proof.
  intro pos. split.
  - intros [a ok]. apply (@GuardRaised.necessary h k collapsed n a pos (or_introl eq_refl)).
    intros u bound. apply ok,enough,bound.
  - intro room. destruct (proj2 (@GuardRank.optimum h k n pos) room) as [a works].
    exists a. intros u bound. rewrite (works u (proj1 bound)). now apply equivalent.
Qed.

Print Assumptions enough.
Print Assumptions escape.
Print Assumptions equivalent.
Print Assumptions optimum.
