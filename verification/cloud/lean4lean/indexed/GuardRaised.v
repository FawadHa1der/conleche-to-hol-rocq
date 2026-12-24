(** The origin consumes one more query. Only inputs vanishing at
    the origin must satisfy the pointwise promise. *)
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

Definition fits h k u := vlevel_wf (width h k) u /\
  (val [] u=0 -> forall xs, val xs u<=val xs (base h k)).

Definition solves h k (P:VEnv -> Prop) n (a:machine n) :=
  forall u, fits h k u -> (run a u=true <-> P (env (h+k) u (out h k))).

Lemma later h k u : GuardBound.bounded h k u -> fits h k u.
Proof. intros [wf le]. split;auto. Qed.

Lemma lifted h k u : vlevel_wf (width h k) u -> fits h k (GuardRaise.shift u).
Proof.
  intro wf. split;[apply GuardRaise.scoped,wf|].
  intro false. change (Nat.max 1 (val [] u)=0) in false. lia.
Qed.

Section Lower.
Variables (h k:nat) (P:VEnv -> Prop) (n:nat) (a:machine n).
Hypothesis pos : 0<h.
Hypothesis choice : goal h k P.
Hypothesis ok : solves h k P a.

Lemma needed u : GuardBound.bounded h k u ->
  (forall xs, 0<val xs (base h k) -> 0<val xs u) ->
  P (env (h+k) u (out h k)) ->
  exists xs, In xs (GuardBudget.probes a (base h k)) /\ val xs u<>val xs (base h k).
Proof.
  intros bound live yes.
  assert (hit : run a u=true) by (apply (@ok _ (later bound)),yes).
  apply (@GuardBudget.saving n a (base h k) u (GuardRaise.shift u) (proj2 bound)).
  - intros xs high. symmetry. apply GuardRaise.unchanged,live,high.
  - rewrite hit. intro eq. apply (proj1 (@MarkerLower.classify h k P pos choice)).
    assert (wf : GuardBound.bounded h k (base h k))
      by exact (conj (proj1 (formed_all h k [] 0)) (fun _=>le_n _)).
    apply (@ok _ (later wf)). now symmetry.
  - rewrite hit. intro eq. apply (@GuardRaise.fails h k u P choice (proj1 bound)).
    apply (@ok _ (@lifted h k u (proj1 bound))). now symmetry.
Qed.

Theorem necessary : S (S (amount h k))<=n.
Proof.
  assert (saved : S (amount h k)<=length (GuardBudget.probes a (base h k))).
  { apply GuardBound.extra.
    - assert (bound : GuardBound.bounded h k (GuardDrop.drop h k))
        by exact (conj (GuardDrop.scoped h k) (GuardDrop.below h k)).
      apply (needed bound);[intro xs;exact (@GuardRaise.extra h k xs pos)|].
      apply (@GuardBound.criterion h k _ P pos choice bound).
      exists (GuardLimit.point h). apply GuardDrop.repair.
    - intros t label.
      assert (member : candidate h k (variant h k t)) by (right;exists t;auto).
      apply (@needed _ (conj (scoped member) (below h k t))).
      + intro xs. exact (@GuardRaise.old h k t xs pos).
      + exact (proj2 (@MarkerLower.classify h k P pos choice) t label). }
  rewrite GuardBudget.size in saved. lia.
Qed.
End Lower.

Theorem hidden h k n (t:machine n) (P:VEnv -> Prop) :
  0 < h -> goal h k P ->
  (forall u, vlevel_wf (width h k) u -> (run t u = true <-> P (env (h+k) u (out h k)))) ->
  S (S (amount h k)) <= n.
Proof.
  intros pos choice ok. apply (@necessary h k P n t pos choice).
  intros u [wf _]. apply ok,wf.
Qed.

Theorem both h k n (t:strategy n) : 0 < h -> WinnerGame.solves (h+k) t ->
  S (S (amount h k)) <= n.
Proof.
  intros pos good. apply (@hidden h k n (WinnerGame.freeze t (out h k)) collapsed pos);[now left|].
  intros u wu. rewrite WinnerGame.frozen. apply good;[exact wu|].
  exact (proj2 (proj2 (proj2 (formed_all h k [] 0)))).
Qed.

Print Assumptions needed.
Print Assumptions necessary.
Print Assumptions hidden.
Print Assumptions both.
