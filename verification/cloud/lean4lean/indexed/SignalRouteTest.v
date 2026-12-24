(** Adaptive escape tests for the fixed marker output. Reuse the
    singleton reading at each outside slot as the local signal bound.
    The input has zero origin and need not be dominated. *)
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
From Joint Require GuardDrop GuardSignal GuardLimit GuardRay.

From Joint Require Import SignalRoute.

Definition found h k u := escapes (fun _=>u) [(nameF,out h k)].

Definition finish h k seen :=
  query (line h k k 0) (fun m =>
    query (line h k k (S m)) (fun z => stop (seen || (z<=?m)))).

Definition resume h k m seen :=
  query (line h k k (S m)) (fun z => stop (seen || (z<=?m))).

Lemma finished h k u seen :
  run (finish h k seen) u=true <-> seen=true \/ route h k k u.
Proof. unfold finish,route. cbn [run]. now rewrite orb_true_iff,Nat.leb_le. Qed.

Lemma resumed h k u m seen : val (GuardLimit.point h) u=m ->
  (run (resume h k m seen) u=true <-> seen=true \/ route h k k u).
Proof.
  intros <-. unfold resume,route. cbn [run]. now rewrite orb_true_iff,Nat.leb_le,top_base.
Qed.

Fixpoint twice n := match n with 0=>0 | S j=>S (S (twice j)) end.
Lemma count n : twice n=2*n.
Proof. induction n;cbn [twice];lia. Qed.

Section Search.
Variable h k n:nat.
Variable done : bool -> machine n.

Fixpoint sides j seen : machine (twice j+n) :=
  match j with
  | 0 => done seen
  | S i => query (axis (h+i)) (fun m =>
      query (line h k i (S m)) (fun z =>
        sides i (seen || (m=?0) || (z<=?m))))
  end.

Fixpoint start i seen : machine (i+(twice k+n)) :=
  match i with
  | 0 => sides k seen
  | S j => query (axis j) (fun m => start j (seen || (m=?0)))
  end.

Variable u:VLevel.
Hypothesis ending : forall seen, run (done seen) u=true <-> seen=true \/ route h k k u.

Lemma scanned j seen : j<=k ->
  (run (sides j seen) u=true <->
   seen=true \/ route h k k u \/
     exists i,i<j /\ (val (axis (h+i)) u=0 \/ route h k i u)).
Proof.
  revert seen. induction j as [|j ih];intros seen le.
  - cbn [sides]. rewrite ending. split;[tauto|intros [a|[a|[i [lt _]]]];auto;lia].
  - cbn [sides run]. rewrite ih by lia. rewrite !orb_true_iff,Nat.eqb_eq,Nat.leb_le.
    assert (branch : route h k j u <->
      val (line h k j (S (val (axis (h+j)) u))) u<=val (axis (h+j)) u).
    { unfold route. now rewrite side_base by lia. }
    rewrite <-branch. split.
    + intros [[[yes|zero]|hit]|[top|[i [small test]]]];try tauto.
      * right;right. exists j. split;auto.
      * right;right. exists j. split;auto.
      * right;right. exists i. split;[lia|assumption].
    + intros [yes|[top|[i [lt e]]]];try tauto.
      destruct (Nat.eq_dec i j) as [->|ne];[tauto|right;right;exists i;split;[lia|assumption]].
Qed.

Lemma marked i seen :
  run (start i seen) u=true <->
    run (sides k seen) u=true \/ exists j,j<i /\ val (axis j) u=0.
Proof.
  revert seen. induction i as [|i ih];intro seen.
  - cbn [start]. split;[auto|intros [yes|[j [lt _]]];[assumption|lia]].
  - cbn [start run]. rewrite ih,!scanned by lia. rewrite orb_true_iff,Nat.eqb_eq.
    split.
    + intros [[[yes|zero]|other]|[j [lt hit]]];try tauto.
      * right. exists i. split;auto.
      * right. exists j. split;[lia|assumption].
    + intros [yes|[j [lt hit]]];[tauto|].
      destruct (Nat.eq_dec j i) as [->|ne];[tauto|right;exists j;split;[lia|assumption]].
Qed.

Theorem search : vlevel_wf (width h k) u -> val [] u=0 ->
  (run (start h false) u=true <-> found h k u).
Proof.
  intros wf zero. unfold found. rewrite (SignalRoute.exact wf zero),marked,scanned by lia.
  unfold axes,routes. split.
  - intros [[bad|[free|[i [lt [paid|free]]]]]|[j [small hit]]].
    + discriminate.
    + right. exists k. auto.
    + left. exists (h+i). split;[lia|assumption].
    + right. exists i. split;[lia|assumption].
    + left. exists j. split;[lia|assumption].
  - intros [[i [lt hit]]|[j [le free]]].
    + destruct (lt_dec i h) as [early|late];[right;now exists i|].
      left;right;right. exists (i-h). replace (h+(i-h)) with i by lia. split;[lia|auto].
    + left;right. destruct (Nat.eq_dec j k) as [->|ne];[now left|].
      right. exists j. split;[lia|auto].
Qed.
End Search.

Definition test h k := start h k (finish h k) h false.
Definition after h k m := start h k (resume h k m) h false.

Theorem correct h k u : vlevel_wf (width h k) u -> val [] u=0 ->
  (run (test h k) u=true <-> found h k u).
Proof. exact (@search h k 2 (finish h k) u (finished h k u)). Qed.

Theorem known h k m u : val (GuardLimit.point h) u=m ->
  vlevel_wf (width h k) u -> val [] u=0 ->
  (run (after h k m) u=true <-> found h k u).
Proof.
  intro eq. apply (@search h k 1 (resume h k m) u). intros. now apply resumed.
Qed.

Theorem machine_cost h k :
  exists a:machine (h+2*k+2), forall u, vlevel_wf (width h k) u -> val [] u=0 ->
    (run a u=true <-> escapes (fun _=>u) [(nameF,out h k)]).
Proof.
  replace (h+2*k+2) with (h+(twice k+2)) by (rewrite count;lia).
  exists (test h k). exact (@correct h k).
Qed.

Theorem marginal_cost h k m :
  exists a:machine (h+2*k+1), forall u, val (GuardLimit.point h) u=m ->
    vlevel_wf (width h k) u -> val [] u=0 ->
    (run a u=true <-> escapes (fun _=>u) [(nameF,out h k)]).
Proof.
  replace (h+2*k+1) with (h+(twice k+1)) by (rewrite count;lia).
  exists (after h k m). exact (@known h k m).
Qed.

Print Assumptions finished.
Print Assumptions resumed.
Print Assumptions scanned.
Print Assumptions marked.
Print Assumptions search.
Print Assumptions correct.
Print Assumptions known.
Print Assumptions machine_cost.
Print Assumptions marginal_cost.
