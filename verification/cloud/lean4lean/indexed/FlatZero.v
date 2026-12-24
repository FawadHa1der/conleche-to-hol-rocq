From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount SupportWeight
  WinnerPeak WinnerErase WinnerFocus WinnerWorld WinnerCount WinnerLower WindowCount
  WindowGuard WindowWorld BlindRowMachine BothTotal MarkerWorld PeakCuts
  SignalRoute SignalRouteFast SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require GuardLimit GuardSignal FilterHeavy FilterTotal FilterLight PeakMachine
  DepthSmall DepthFloor DepthTotal EscapePack EscapeLock.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation solves h k := (DepthTotal.bounded h k 0).

From Joint Require FlatLoud FlatQuiet FlatCost GuardRaise PeakStatic.
Local Abbreviation answer := PeakStatic.answer.

From Joint Require FilterHit.
From Joint Require Import FlatList.
(** With no markers, the all-marker line is just the signal axis.
    Zero on that axis pays every cut without a depth promise. *)
Lemma axes_all k u : vlevel_wf (width 0 k) u ->
  (any_axis (S k) u <-> total 0 k u).
Proof.
  intro wf. split.
  - intros [i [lt off]]. destruct (Nat.eq_dec i k) as [->|ne].
    + assert (orig:val [] u=0) by (now apply ZeroFace.zero in off as [z _]).
      assert (low:forall t,val (line 0 k k t) u=0).
      { intro t. rewrite last. change (val (spike k t) u=0).
        destruct t;[|now apply axis_test;lia].
        rewrite <-orig at 2. apply ext. intro j. rewrite slot,nth_overflow by (cbn;lia).
        destruct (j=?k);reflexivity. }
      assert (free:route 0 k k u).
      { apply constant. intro t. now rewrite !low. }
      apply FilterHit.classify;[assumption|]. split;[assumption|].
      split;[apply FilterHit.route_hit with k;[assumption|rewrite low;lia]|].
      split;[apply FilterHit.route_hit with k;[assumption|rewrite low;lia]|].
      right;exists k;auto.
    + apply FilterHit.free_axis;[assumption|]. exists i. split;[lia|assumption].
  - rewrite FilterHit.classify by assumption.
    intros [orig [_ [_ [[i [lt off]]|free]]]];[exists i;split;[lia|assumption]|].
    exists k. split;[lia|]. destruct (Nat.eq_dec (val (axis k) u) 0);[assumption|].
    exfalso. apply (@signal_on 0 k u orig);[cbn [Nat.add];lia|assumption].
Qed.

Definition fixed k n (promise:VLevel->Prop) :=
  exists qs (read:list nat->bool), length qs=n /\
    forall u,vlevel_wf (width 0 k) u -> promise u ->
      (read (answer qs u)=true <-> total 0 k u).

Definition adaptive k n (promise:VLevel->Prop) :=
  exists a:machine n,forall u,vlevel_wf (width 0 k) u -> promise u ->
    (run a u=true <-> total 0 k u).

Lemma upper k n P : S k<=n -> fixed k n P.
Proof.
  intro le. exists (map axis (seq 0 n)),
    (fun rs=>existsb (Nat.eqb 0) (firstn (S k) rs)).
  split;[rewrite length_map,length_seq;lia|]. intros u wf dep.
  rewrite <-(@axes_all k u wf). unfold answer.
  rewrite existsb_exists,map_map,firstn_map.
  replace n with (S k+(n-S k)) by lia.
  rewrite seq_app,firstn_app,length_seq,Nat.sub_diag,firstn_O,app_nil_r.
  rewrite firstn_all2 by (rewrite length_seq;lia).
  split.
  - intros [x [mem hit]]. apply in_map_iff in mem as [i [<- m]]. apply in_seq in m.
    exists i. split;[lia|]. apply Nat.eqb_eq in hit. symmetry;assumption.
  - intros [i [lt free]]. exists (val (axis i) u). split.
    + apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
    + now rewrite free.
Qed.

Lemma play k n P : fixed k n P -> adaptive k n P.
Proof.
  intros [qs [read [<- good]]]. exists (ask qs read). intros u wf ok.
  rewrite (proj1 (plays _ _ _)). now apply good.
Qed.

Theorem optimal k n (P:VLevel->Prop) :
  (forall u,depth u=0 -> P u) ->
  (fixed k n P <-> S k<=n) /\ (adaptive k n P <-> S k<=n).
Proof.
  intro incl. assert (low:adaptive k n P -> S k<=n).
  { intros [a good]. apply (@FlatLoud.lower 0 k n a).
    intros u wf dep. apply good;[assumption|apply incl;lia]. }
  split;split;[intro a;now apply low,play|apply upper|apply low|intro le;now apply play,upper].
Qed.

Corollary unbounded k n :
  (fixed k n (fun _=>True) <-> S k<=n) /\
  (adaptive k n (fun _=>True) <-> S k<=n).
Proof. apply optimal;auto. Qed.

Corollary bounded k n D :
  (fixed k n (fun u=>depth u<=D) <-> S k<=n) /\
  (adaptive k n (fun u=>depth u<=D) <-> S k<=n).
Proof. apply optimal;intros;lia. Qed.

Print Assumptions axes_all.
Print Assumptions upper.
Print Assumptions play.
Print Assumptions optimal.
Print Assumptions unbounded.
Print Assumptions bounded.

Theorem exact k n D :
  (fixed k n (fun u=>depth u=D) <-> S k<=n) /\
  (adaptive k n (fun u=>depth u=D) <-> S k<=n).
Proof.
  assert (lower:adaptive k n (fun u=>depth u=D) -> S k<=n).
  { intros [a ok]. apply (proj1 (proj2 (bounded k n D))).
    exists a. exact (proj1 (@DepthFloor.padding 0 k D n a) ok). }
  split;split;[intro a;now apply lower,play|apply upper|apply lower|intro le;now apply play,upper].
Qed.

Print Assumptions exact.
