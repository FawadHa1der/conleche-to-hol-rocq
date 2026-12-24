(** The feasible count-height region for the public marker family.
    One machine attains both separate minima and respects the cap
    even for unreachable branches. Lower bounds require only actual
    transcripts, even just those of inputs at the exact depth. *)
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

From Joint Require SignalExact SignalTwo JointFlat JointDeep.

Lemma grow p q n (a:machine n) : p<=q -> legal p a -> legal q a.
Proof.
  intro le. induction a as [b|n xs next ih];intro small;[exact I|].
  destruct small as [first rest]. split.
  - apply Forall_forall. intros x hit.
    apply Forall_forall with (x:=x) in first;[lia|assumption].
  - intro y. apply ih,rest.
Qed.

Lemma two D : exists a:machine (RangeTotal.cost 1 0 D),
  DepthTotal.bounded 1 0 D a /\ legal (SignalCap.cap 1 0 D) a.
Proof.
  rewrite (proj1 (proj2 (proj2 (SignalTwo.simultaneous D)))).
  set (q:=SignalCap.cap 1 0 D).
  exists (SignalTwo.first q). split;[apply SignalTwo.decide|].
  assert (one:1<=q) by (change (1<=Nat.min (S (S D)) 4);lia).
  split.
  - unfold short. constructor;[assumption|]. constructor;[lia|constructor].
  - intro y. split;[|intro;exact I].
    destruct (y<?q);[constructor|]. constructor;[assumption|constructor].
Qed.

Theorem simultaneous h k D : exists a:machine (RangeTotal.cost h k D),
  DepthTotal.bounded h k D a /\ legal (SignalCap.cap h k D) a.
Proof.
  destruct (le_dec D (width h k)) as [shallow|deep];[now apply JointFlat.tree|].
  destruct (Nat.eq_dec h 0) as [->|pos];[exact (JointFlat.bare k D)|].
  destruct (Nat.eq_dec (h+k) 1) as [one|many].
  - replace h with 1 by lia. replace k with 0 by lia. apply two.
  - apply JointDeep.structural;lia.
Qed.

Lemma sufficient h k D n H :
  RangeTotal.cost h k D<=n -> SignalCap.cap h k D<=H ->
  exists a:machine n,DepthTotal.bounded h k D a /\ legal H a.
Proof.
  intros count height. destruct (simultaneous h k D) as [a [ok safe]].
  destruct (@JointDeepBounds.widen H n _ a count (grow height safe)) as [b [same cap]].
  exists b. split;[|assumption]. intros u wf small. rewrite same. now apply ok.
Qed.

Lemma necessary h k D n H (a:machine n) :
  (forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u) /\ bounded H (transcript a u)) ->
  RangeTotal.cost h k D<=n /\ SignalCap.cap h k D<=H.
Proof.
  intro ok. split.
  - apply (proj1 (RangeTotal.exact h k D n)). exists a.
    intros u wf dep. exact (proj1 (ok u wf dep)).
  - apply SignalExact.lower. now exists n,a.
Qed.

(** Any promise between exact depth and the full ceiling has the
    same feasible region, even if it is not invariant under padding. *)
Definition works h k (P:VLevel->Prop) n (a:machine n) :=
  forall u,vlevel_wf (width h k) u -> P u ->
    (run a u=true <-> total h k u).

Theorem rectangle h k D n H (P:VLevel->Prop) :
  (forall u,depth u=D -> P u) -> (forall u,P u -> depth u<=D) ->
  let price := RangeTotal.cost h k D<=n /\ SignalCap.cap h k D<=H in
  ((exists a:machine n,works h k P a /\ legal H a) <-> price) /\
  ((exists a:machine n,forall u,vlevel_wf (width h k) u -> P u ->
     (run a u=true <-> total h k u) /\ bounded H (transcript a u)) <-> price).
Proof.
  intros all_exact no_larger price.
  assert (high:price -> exists a:machine n,works h k P a /\ legal H a).
  { intros [count height].
    destruct (@sufficient h k D n H count height) as [a [ok cap]].
    exists a. split;[|assumption]. intros u wf holds. apply ok;auto. }
  split.
  - split;[|assumption]. intros [a [ok safe]].
    apply (@necessary h k D n H a). intros u wf exact_d.
    split;[apply ok;auto|now apply JointDeepBounds.trace].
  - split.
    + intros [a ok]. apply (@necessary h k D n H a).
      intros u wf exact_d. apply ok;auto.
    + intro room. destruct (high room) as [a [ok safe]]. exists a.
      intros u wf holds. split;[now apply ok|now apply JointDeepBounds.trace].
Qed.

Theorem optimal h k D n H :
  (exists a:machine n,DepthTotal.bounded h k D a /\ legal H a) <->
  RangeTotal.cost h k D<=n /\ SignalCap.cap h k D<=H.
Proof.
  exact (proj1 (@rectangle h k D n H (fun u=>depth u<=D) (fun _ e=>Nat.eq_le_incl _ _ e) (fun _ x=>x))).
Qed.

Theorem exact h k D n H :
  (exists a:machine n,(forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u)) /\ legal H a) <->
  RangeTotal.cost h k D<=n /\ SignalCap.cap h k D<=H.
Proof.
  exact (proj1 (@rectangle h k D n H (fun u=>depth u=D) (fun _ x=>x) (fun _ e=>Nat.eq_le_incl _ _ e))).
Qed.

Print Assumptions grow.
Print Assumptions two.
Print Assumptions simultaneous.
Print Assumptions sufficient.
Print Assumptions necessary.
Print Assumptions rectangle.
Print Assumptions optimal.
Print Assumptions exact.
