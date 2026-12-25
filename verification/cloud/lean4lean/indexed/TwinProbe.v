(** Eight fixed queries decide total collapse for a marker and an outside
    coordinate. At the high cut only the pulse and one marker probe can
    survive an expensive free outside line. *)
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
From Joint Require Import FilterHit JointFlatList.
From Joint Require GuardRank GuardCover GuardFocus MarkerCount MarkerSplit
  PeakSpectrum FilterReuse JointDeepRows.

From Joint Require FilterBudget PeakBatch DeepRoster.


(** Compare two winner probes on the same support, even when a
    constant hides the growing branch. The binary support query
    detects the constant. The shifted winner query measures the slope.
    Neither the hidden depth nor a cheap support is assumed. *)
Definition motion d (x p y:nat) :=
  (p=x /\ y=x) \/ (0<p /\ p<=x /\ y=x+d).

Section Motion.
Variables (x p y:list nat) (d:nat).
Hypothesis moves:forall i,motion d (nth i x 0) (nth i p 0) (nth i y 0).

Lemma compatible u :
  (val x u=0 <-> val p u=0) /\ (val x u=0 <-> val y u=0).
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|i];cbn [vlevel_eval];try lia.
  - unfold vlevel_imax_nat. destruct (val x v),(val p v),(val y v);lia.
  - specialize (moves i). unfold motion in moves. lia.
Qed.

Theorem shift u b : val x u<=b <-> val p u<=b /\ val y u<=b+d.
Proof.
  assert (raised:forall a,a+val x u<=b <-> a+val p u<=b /\ a+val y u<=b+d).
  { induction u as [|u ih|u ih v jh|u ih v jh|i];intro a;cbn [vlevel_eval].
    - lia.
    - specialize (ih (S a)). lia.
    - specialize (ih a). specialize (jh a). lia.
    - specialize (ih a). specialize (jh a). pose proof (compatible v).
      unfold vlevel_imax_nat. destruct (val x v),(val p v),(val y v);lia.
    - specialize (moves i). unfold motion in moves. lia. }
  exact (raised 0).
Qed.
End Motion.

Record row := Read { target:list nat; base:list nat; aim:list nat; delta:nat }.
Definition single x := Read x x x 0.
Definition listed qs r := In (base r) qs /\ In (aim r) qs /\
  forall i,motion (delta r) (nth i (target r) 0) (nth i (base r) 0) (nth i (aim r) 0).

Definition test b (g:FilterReuse.oracle) r :=
  (g (base r)<=?b) && (g (aim r)<=?b+delta r).
Definition passes b (g:FilterReuse.oracle) rs := existsb (test b g) rs.
Definition affordable b u xs := exists x,In x xs /\ val x u<=b.

Lemma decode b u qs g rs :
  DeepRoster.knows u qs g -> Forall (listed qs) rs ->
  (passes b g rs=true <-> affordable b u (map target rs)).
Proof.
  intros same all. unfold passes,affordable,test. rewrite existsb_exists.
  split.
  - intros (r & m & ok). exists (target r). split;[now apply in_map|].
    destruct (proj1 (Forall_forall _ _) all r ltac:(assumption)) as [p [y path]].
    rewrite andb_true_iff,!Nat.leb_le,(same _ p),(same _ y) in ok.
    now apply (proj2 (@shift _ _ _ _ path u b)).
  - intros (x & m & ok). apply in_map_iff in m as [r [<- mem]].
    exists r. split;[assumption|].
    destruct (proj1 (Forall_forall _ _) all r ltac:(assumption)) as [p [y path]].
    rewrite andb_true_iff,!Nat.leb_le,(same _ p),(same _ y).
    now apply (proj1 (@shift _ _ _ _ path u b)).
Qed.

Print Assumptions compatible.
Print Assumptions shift.
Print Assumptions decode.
