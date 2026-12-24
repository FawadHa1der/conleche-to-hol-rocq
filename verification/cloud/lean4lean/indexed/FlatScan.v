(** Compile Boolean combinations of fixed lists of probes. *)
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

From Joint Require Import FlatList.

From Joint Require FlatPrice.

Definition observes h k D n (P:VLevel->Prop) :=
  exists qs (read:list nat->bool),length qs=n /\
    forall u,vlevel_wf (width h k) u -> depth u<=D ->
      (read (answer qs u)=true <-> P u).

Lemma combine h k D n m P Q (R:VLevel->Prop) (op:bool->bool->bool) :
  observes h k D n P -> observes h k D m Q ->
  (forall u,vlevel_wf (width h k) u -> depth u<=D -> forall p q,
    (p=true <-> P u) -> (q=true <-> Q u) -> (op p q=true <-> R u)) ->
  observes h k D (n+m) R.
Proof.
  intros [xs [f [<- a]]] [ys [g [<- b]]] join.
  exists (xs++ys),(fun rs=>op (f (firstn (length xs) rs)) (g (skipn (length xs) rs))).
  split;[apply length_app|]. intros u wf dep. unfold answer. rewrite map_app.
  replace (length xs) with (length (map (fun x=>val x u) xs)) by apply length_map.
  rewrite firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag,firstn_O,skipn_O,app_nil_r,app_nil_l.
  apply join;first [assumption|apply a;assumption|apply b;assumption].
Qed.

Lemma ordinary h k D n : observes h k D n (any_axis n).
Proof.
  exists (map axis (seq 0 n)),(existsb (Nat.eqb 0)).
  split;[now rewrite length_map,length_seq|].
  intros u wf dep. unfold answer,any_axis. rewrite existsb_exists,map_map.
  split.
  - intros [x [mem hit]]. apply in_map_iff in mem as [i [<- m]]. apply in_seq in m.
    exists i. split;[lia|]. apply Nat.eqb_eq in hit. symmetry;assumption.
  - intros [i [lt free]]. exists (val (axis i) u). split.
    + apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
    + now rewrite free.
Qed.

Lemma lines h k D : observes h k D (S k) (routes h k).
Proof.
  set (q:=S (S D)).
  exists (map (fun j=>line h k j q) (seq 0 (S k))),(existsb (fun v=>v<?q)).
  split;[now rewrite length_map,length_seq|].
  intros u wf dep. unfold answer. rewrite existsb_exists,map_map.
  assert (test:forall j,j<=k -> (route h k j u <-> val (line h k j q) u<q)).
  { intros j lt. apply ray_test. pose proof (@DepthSmall.bases h k u wf j lt). unfold q;lia. }
  split.
  - intros [x [mem hit]]. apply in_map_iff in mem as [i [<- m]]. apply in_seq in m.
    exists i. split;[lia|]. apply test;[lia|now apply Nat.ltb_lt].
  - intros [i [lt free]]. exists (val (line h k i q) u). split.
    + apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
    + now apply Nat.ltb_lt,test.
Qed.

Lemma origin h k D : observes h k D (FlatPrice.extra D) (fun u=>val [] u=0).
Proof.
  unfold FlatPrice.extra. destruct (Nat.eqb_spec D 0) as [->|ne].
  - exists [],(fun _=>true). split;[reflexivity|].
    intros u wf dep. pose proof (@SignalRoute.upper _ u [] 0 wf
      ltac:(intros;rewrite nth_overflow by (cbn;lia);lia)). intuition lia.
  - exists [[]],(fun rs=>hd 1 rs=?0). split;[reflexivity|].
    intros u _ _. apply Nat.eqb_eq.
Qed.

Print Assumptions combine.
Print Assumptions ordinary.
Print Assumptions lines.
Print Assumptions origin.
