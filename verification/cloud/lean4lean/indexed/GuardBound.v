(** A bounded input can be any scoped universe expression pointwise
    below the reference. There is no edit promise. *)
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
From Joint Require GuardLimit GuardDrop.

Definition bounded h k u := vlevel_wf (width h k) u /\
  forall xs, val xs u <= val xs (base h k).

Definition solves h k (P:VEnv -> Prop) n (a:machine n) :=
  forall u, bounded h k u -> (run a u = true <-> P (env (h+k) u (out h k))).

Lemma criterion h k u P : 0<h -> goal h k P -> bounded h k u ->
  (P (env (h+k) u (out h k)) <-> exists xs, leap u (out h k) (S (width h k)) xs).
Proof.
  intros pos choice [wf le]. pose proof (@critical h k u pos wf le) as both.
  destruct choice as [->| ->];cbv beta zeta in *;tauto.
Qed.

Lemma extra h k qs :
  (exists ys, In ys qs /\ val ys (GuardDrop.drop h k)<>val ys (base h k)) ->
  (forall t, In t (tickets h k) -> exists xs, In xs qs /\ sees h k t xs) ->
  S (amount h k) <= length qs.
Proof.
  intros (ys & mem & diff) all.
  apply GuardDrop.full in diff. apply in_split in mem as [l [r ->]].
  assert (room : length (tickets h k)<=length (l++r)).
  { apply (@pack_both h k (l++r)).
    - intros w i v j xs. exact (@MarkerRepair.separate h k w i v j xs).
    - intros t hit. destruct (all t hit) as [xs [inside changed]].
      exists xs. split;[|assumption]. rewrite in_app_iff in inside |- *. cbn [In] in inside.
      destruct inside as [a|[<-|b]];[auto| |auto].
      exfalso. exact ((GuardDrop.missing hit changed) diff). }
  rewrite MarkerCount.count,length_app in room. rewrite length_app. cbn [length].
  unfold MarkerSplit.charge. lia.
Qed.

Lemma necessary h k P n (a:machine n) :
  0<h -> goal h k P -> solves h k P a -> S (amount h k) <= n.
Proof.
  intros pos choice ok. rewrite <-(HiddenCount.size a (base h k)).
  destruct (@MarkerLower.classify h k P pos choice) as [no yes].
  assert (neg : run a (base h k)<>true).
  { intro hit. apply no,(ok _ (conj (proj1 (formed_all h k [] 0)) (fun _=>le_n _))),hit. }
  apply extra.
  - apply HiddenCount.separate. intro eq. apply neg. rewrite <-eq.
    assert (valid : bounded h k (GuardDrop.drop h k))
      by exact (conj (GuardDrop.scoped h k) (GuardDrop.below h k)).
    apply (ok _ valid),(@criterion h k _ P pos choice valid).
    exists (GuardLimit.point h). apply GuardDrop.repair.
  - intros t m. apply HiddenCount.separate. intro eq. apply neg. rewrite <-eq.
    assert (inset : candidate h k (variant h k t)) by (right;exists t;auto).
    apply (ok _ (conj (scoped inset) (below h k t))),yes,m.
Qed.

Theorem hidden h k n (t:machine n) (P:VEnv -> Prop) :
  0 < h -> goal h k P ->
  (forall u, vlevel_wf (width h k) u -> (run t u = true <-> P (env (h+k) u (out h k)))) ->
  S (amount h k) <= n.
Proof.
  intros pos choice ok. apply (@necessary h k P n t pos choice).
  intros u [wf _]. apply ok,wf.
Qed.

Theorem both h k n (t:strategy n) : 0 < h -> WinnerGame.solves (h+k) t ->
  S (amount h k) <= n.
Proof.
  intros pos good. apply (@hidden h k n (WinnerGame.freeze t (out h k)) collapsed pos);[now left|].
  intros u wu. rewrite WinnerGame.frozen. apply good;[exact wu|].
  exact (proj2 (proj2 (proj2 (formed_all h k [] 0)))).
Qed.

Print Assumptions criterion.
Print Assumptions extra.
Print Assumptions necessary.
Print Assumptions hidden.
Print Assumptions both.
