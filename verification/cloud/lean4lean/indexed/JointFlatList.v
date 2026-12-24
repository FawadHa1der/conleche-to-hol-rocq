(** The fixed-list optima for both resources are compatible too.
    Give a height invariant to each component of the shallow list. *)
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
Local Unset Lia Cache.
From Joint Require Import WinnerHeight.
From Joint Require FlatUpper FlatCost FlatZero RangeTotal SignalCap.

From Joint Require Import JointDeepBounds.

From Joint Require Import FlatList.
From Joint Require FlatFixed FlatPrice SignalExact PeakStatic JointFlat.

Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation cost := FlatPrice.cost.
Local Abbreviation cap := SignalCap.cap.

Definition observes h k D n (P:VLevel->Prop) :=
  exists qs (read:list nat->bool),length qs=n /\ bounded (cap h k D) qs /\
    forall u,vlevel_wf (width h k) u -> depth u<=D ->
      (read (answer qs u)=true <-> P u).

Lemma combine h k D n m P Q (R:VLevel->Prop) (op:bool->bool->bool) :
  observes h k D n P -> observes h k D m Q ->
  (forall u,vlevel_wf (width h k) u -> depth u<=D -> forall p q,
    (p=true <-> P u) -> (q=true <-> Q u) -> (op p q=true <-> R u)) ->
  observes h k D (n+m) R.
Proof.
  intros (xs & f & <- & cap1 & a) (ys & g & <- & cap2 & b) join.
  exists (xs++ys),(fun rs=>op (f (firstn (length xs) rs)) (g (skipn (length xs) rs))).
  split;[apply length_app|]. split;[now apply Forall_app|].
  intros u wf dep. unfold answer. rewrite map_app.
  replace (length xs) with (length (map (fun x=>val x u) xs)) by apply length_map.
  rewrite firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag,firstn_O,skipn_O,app_nil_r,app_nil_l.
  apply join;first [assumption|apply a;assumption|apply b;assumption].
Qed.

Lemma ordinary h k D n : observes h k D n (any_axis n).
Proof.
  exists (map axis (seq 0 n)),(existsb (Nat.eqb 0)).
  split;[now rewrite length_map,length_seq|].
  split.
  { apply Forall_forall. intros x m. apply in_map_iff in m as [i [<- _]].
    apply axis_ok. unfold cap. destruct (h=?0),(h+k=?1);lia. }
  intros u wf dep. unfold answer,any_axis. rewrite existsb_exists,map_map.
  split.
  - intros [x [mem hit]]. apply in_map_iff in mem as [i [<- m]]. apply in_seq in m.
    exists i. split;[lia|]. apply Nat.eqb_eq in hit. symmetry;assumption.
  - intros [i [lt free]]. exists (val (axis i) u). split.
    + apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
    + now rewrite free.
Qed.

Lemma routes_at h k D : 0<h -> D<=width h k -> observes h k D (S k) (routes h k).
Proof.
  intros pos room. set (q:=S (S D)).
  exists (map (fun j=>line h k j q) (seq 0 (S k))),(existsb (fun v=>v<?q)).
  split;[now rewrite length_map,length_seq|].
  split.
  { rewrite (@JointFlat.height_pos h k D pos room).
    apply Forall_forall. intros x mem. apply in_map_iff in mem as [j [<- _]].
    apply line_ok;unfold q;lia. }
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
  - exists [],(fun _=>true). split;[reflexivity|]. split;[constructor|].
    intros u wf dep. pose proof (@SignalRoute.upper _ u [] 0 wf
      ltac:(intros;rewrite nth_overflow by (cbn;lia);lia)). intuition lia.
  - exists [[]],(fun rs=>hd 1 rs=?0). split;[reflexivity|].
    split;[repeat constructor|]. intros u _ _. apply Nat.eqb_eq.
Qed.

Theorem upper h k D : D<=width h k -> observes h k D (cost h k D) (total h k).
Proof.
  intro small. unfold cost. destruct (Nat.eqb_spec h 0) as [->|ne].
  - destruct (@ordinary 0 k D (S k)) as (qs & read & len & low & good).
    exists qs,read. split;[exact len|]. split;[exact low|]. intros u wf dep.
    rewrite (good u wf dep). now apply FlatZero.axes_all.
  - assert (seen:observes h k D (h+k+S k) (fun u=>axes h k u \/ routes h k u)).
    { apply (@combine _ _ _ _ _ _ _ _ orb (ordinary h k D (h+k))
        (@routes_at h k D ltac:(lia) small)).
      intros u wf dep p q a b. rewrite orb_true_iff,a,b. reflexivity. }
    replace (width h k+k) with (h+k+S k) by (unfold width;lia).
    apply (@combine _ _ _ _ _ _ _ _ andb seen (origin h k D)).
    intros u wf dep p q a b.
    rewrite andb_true_iff,a,b,(@DepthSmall.shallow h k u wf ltac:(lia)). tauto.
Qed.

Definition fixed h k D n H :=
  exists qs read,length qs=n /\ bounded H qs /\ works h k D qs read.

Theorem optimal h k D n H : D<=width h k ->
  (fixed h k D n H <-> cost h k D<=n /\ cap h k D<=H).
Proof.
  intro room. split.
  - intros (qs & read & <- & low & ok). split.
    + exact (@FlatPrice.lower h k D qs read ok).
    + apply (proj1 (SignalExact.optimum h k D H)). now exists qs,read.
  - intros [count height]. destruct (@upper h k D room) as (qs & read & len & low & ok).
    exists (qs++repeat [] (n-cost h k D)),(fun rs=>read (firstn (length qs) rs)).
    split;[rewrite length_app,repeat_length;lia|]. split.
    + apply Forall_app. split;[exact (WinnerHeight.monotone height low)|].
      generalize (n-cost h k D) as m. intro m. induction m;[constructor|].
      constructor;[constructor|assumption].
    + intros u wf dep. unfold answer. rewrite map_app. replace (length qs) with
        (length (map (fun x=>val x u) qs)) by apply length_map.
      rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r. now apply ok.
Qed.

Theorem exact h k D n H : D<=width h k ->
  ((exists qs (read:list nat->bool),length qs=n /\ bounded H qs /\
    forall u,vlevel_wf (width h k) u -> depth u=D ->
      (read (answer qs u)=true <-> total h k u)) <-> cost h k D<=n /\ cap h k D<=H).
Proof.
  intro room. rewrite <-(@optimal h k D n H room).
  split;intros (qs & read & len & low & ok);exists qs,read;
    split;[exact len| |exact len|];split;[exact low| |exact low|];intros u wf dep.
  - specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf) (DepthFloor.pad_depth dep)).
    rewrite FlatFixed.pad,(@DepthFloor.pad_total h k D u wf) in ok. exact ok.
  - apply ok;auto;lia.
Qed.

Print Assumptions combine.
Print Assumptions ordinary.
Print Assumptions routes_at.
Print Assumptions origin.
Print Assumptions upper.
Print Assumptions optimal.
Print Assumptions exact.
