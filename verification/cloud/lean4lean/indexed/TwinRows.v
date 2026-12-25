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

From Joint Require Import TwinProbe.

(** Height q=4+m. Reuse each delayed outside signal both for
    its escape test and as a shifted low and high winner. *)
Definition probes m :=
  [[]; [1]; [5]; line 1 2 2 (4+m);
   [0;1;0;0]; [0;5;0;0]; [0;1;0;1]; [0;4;0;1]; line 1 2 0 (4+m);
   [0;0;1;0]; [0;0;5;0]; [0;0;1;1]; [0;0;4;1]; line 1 2 1 (4+m);
   [0;1;3;0]; [0;3;1;0]; [0;1;1;2]; [0;1;2;1]; [0;2;1;1];
   [1;4;0;0]; [4;1;0;0]; [1;1;0;3]; [1;3;0;1]; [3;1;0;1];
   [1;0;4;0]; [4;0;1;0]; [1;0;1;3]; [1;0;3;1]; [3;0;1;1]].

Definition lows m :=
  [single [1];
   Read [0;4;0;0] [0;1;0;0] [0;5;0;0] 1;
   Read [0;0;4;0] [0;0;1;0] [0;0;5;0] 1;
   single [0;1;3;0]; single [0;3;1;0];
   Read [0;1;0;3] [0;1;0;1] (line 1 2 0 (4+m)) (S m);
   Read [0;3;0;1] [0;1;0;1] [0;4;0;1] 1;
   Read [0;0;1;3] [0;0;1;1] (line 1 2 1 (4+m)) (S m);
   Read [0;0;3;1] [0;0;1;1] [0;0;4;1] 1;
   single [0;1;1;2]; single [0;1;2;1]; single [0;2;1;1]].

Definition highs m :=
  [single [5]; single [0;5;0;0]; single [0;0;5;0];
   Read [0;1;0;4] [0;1;0;1] (line 1 2 0 (4+m)) m;
   single [0;4;0;1];
   Read [0;0;1;4] [0;0;1;1] (line 1 2 1 (4+m)) m;
   single [0;0;4;1];
   single [1;4;0;0]; single [4;1;0;0]; single [1;1;0;3];
   single [1;3;0;1]; single [3;1;0;1];
   single [1;0;4;0]; single [4;0;1;0]; single [1;0;1;3];
   single [1;0;3;1]; single [3;0;1;1]].

Local Ltac seen := repeat first [left;reflexivity|right].
Local Ltac checkrows :=
  repeat (constructor; [split;[seen|];split;[seen|];
    intros [|[|[|[|[|j]]]]]; unfold motion;cbn;lia|]);constructor.

Lemma low_rows m : Forall (listed (probes m)) (lows m).
Proof. checkrows. Qed.

Lemma high_rows m : Forall (listed (probes m)) (highs m).
Proof. checkrows. Qed.

Lemma low_hit u m : hit 1 2 u 5 <-> affordable 5 u (map target (lows m)).
Proof.
  unfold hit,affordable. rewrite (@GuardCover.sufficient 1 2 u).
  change (GuardCover.batch 1 2) with (map target (lows m)).
  split.
  - intros (x & mem & cheap & _). now exists x.
  - intros (x & mem & cheap). exists x. split;[assumption|]. split;[assumption|].
    cbn [map target single lows In] in mem.
    repeat destruct mem as [<-|mem];try contradiction;vm_compute;lia.
Qed.

Lemma high_enough u m : affordable 6 u (map target (highs m)) -> hit 1 2 u 6.
Proof.
  intros (x & mem & cheap). exists x. split;[assumption|].
  cbn [map target single highs In] in mem.
  repeat destruct mem as [<-|mem];try contradiction;vm_compute;lia.
Qed.

Lemma covered m j x : j<2 -> In x (FilterBudget.batch 1 2 j) ->
  x=line 1 2 2 7 \/ In x (map target (highs m)).
Proof.
  intro lt. assert (j=0 \/ j=1) by lia.
  destruct H as [->| ->];intro mem;vm_compute in mem;
    repeat destruct mem as [<-|mem];try contradiction;seen.
Qed.

Lemma high_hit u m j : j<2 -> 6<val (axis (1+j)) u ->
  hit 1 2 u 6 -> route 1 2 2 u \/ affordable 6 u (map target (highs m)).
Proof.
  intros lt cost. rewrite (@smaller 1 2 j u lt cost).
  intros (x & mem & cheap & _).
  destruct (@covered m j x lt mem) as [->|ok].
  - left. apply constant. apply (@SignalRoute.local 1 2 2 u 7). apply Nat.lt_succ_r. exact cheap.
  - right. now exists x.
Qed.

Print Assumptions low_rows.
Print Assumptions high_rows.
Print Assumptions low_hit.
Print Assumptions high_enough.
Print Assumptions covered.
Print Assumptions high_hit.
