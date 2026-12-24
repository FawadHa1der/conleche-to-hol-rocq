(** Exact least coordinate bound for deciding total collapse.
    The necessity result only bounds the transcript on promised
    inputs. The positive strategy is already a single fixed list. *)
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
From Joint Require Import WinnerHeight.
From Joint Require FlatZero RangeTotal PeakStaticTwo SignalTable.

From Joint Require Import SignalCap.
From Joint Require HeightPair.

From Joint Require Import SignalEdge.
From Joint Require HeightForce.

Definition fits h k D H :=
  exists n (a:machine n),forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u) /\ bounded H (transcript a u).

Lemma weaken h k D H : controlled h k D H -> fits h k D H.
Proof.
  intros [n [a [ok small]]]. exists n,a. intros u wf dep.
  split;[apply ok;auto;lia|apply small].
Qed.

Section Limit.
Variables (h k D H n:nat) (a:machine n).
Hypothesis good:forall u,vlevel_wf (width h k) u -> depth u=D ->
    (run a u=true <-> total h k u) /\ bounded H (transcript a u).

Lemma query_pair u v :
  vlevel_wf (width h k) u -> vlevel_wf (width h k) v ->
  depth u<=D -> depth v<=D -> total h k u -> ~total h k v ->
  exists xs,(forall i,nth i xs 0<=H) /\ val xs u<>val xs v.
Proof.
  intros wu wv du dv yes no.
  destruct (@good _ (DepthFloor.pad_scoped D wu) (@DepthFloor.pad_depth D u du)) as [left_ limit].
  destruct (@good _ (DepthFloor.pad_scoped D wv) (@DepthFloor.pad_depth D v dv)) as [right_ _].
  rewrite DepthFloor.pad_total in left_ by assumption.
  rewrite DepthFloor.pad_total in right_ by assumption.
  assert (diff:run a (DepthFloor.pad D u)<>run a (DepthFloor.pad D v)).
  { intro eq. apply no,right_. rewrite <-eq. now apply left_. }
  destruct (@HeightForce.common n a _ _ diff) as [xs [mem [_ sep]]].
  rewrite !DepthFloor.pad_eval in sep. exists xs. split;[|exact sep].
  intro i. exact (@coord H _ xs i limit mem).
Qed.
End Limit.

Theorem lower h k D H : fits h k D H -> cap h k D<=H.
Proof.
  intros [n [a ok]]. unfold cap. destruct (Nat.eqb_spec h 0) as [->|pos].
  - destruct (bare k) as [yes no].
    destruct (@query_pair 0 k D H n a ok VLZero (peak (S k)) I
      (@FlatLoud.peak_wf (S k) (S k) (le_n _)) (Nat.le_0_l _)
      ltac:(rewrite peak0;lia) yes no) as [xs [limit diff]].
    pose proof (@SignalRoute.peak_cap (S k) xs H (fun i _=>limit i)).
    change (0<>val xs (peak (S k))) in diff. lia.
  - set (d:=if h+k=?1 then Nat.min D 2 else D).
    assert (le:d<=D) by (unfold d;destruct (_=?_);lia).
    assert (small:h+k=1 -> d<=2) by (unfold d;intros ->;cbn;lia).
    destruct (@marked h k d ltac:(lia) small) as [yes no].
    destruct (HeightPair.scoped h k d) as [wu wv].
    destruct (HeightPair.depths h k d) as [du dv].
    destruct (@query_pair h k D H n a ok _ _ wu wv ltac:(lia) ltac:(lia) yes no)
      as [xs [limit diff]].
    assert (S (S d)<=H).
    { specialize (limit (h+k)). destruct (le_dec (S (S d)) H);[lia|].
      exfalso. apply diff. apply HeightPair.hidden;lia. }
    unfold d in *. destruct (h+k=?1);lia.
Qed.

Theorem optimum h k D H :
  (fixed h k D H <-> cap h k D<=H) /\
  (controlled h k D H <-> cap h k D<=H) /\
  (fits h k D H <-> cap h k D<=H).
Proof.
  assert (suff:cap h k D<=H -> fixed h k D H).
  { intro le. destruct (upper h k D) as (qs & read & small & ok).
    exists qs,read. exact (conj (WinnerHeight.monotone le small) ok). }
  pose proof (@play h k D H). pose proof (@weaken h k D H). pose proof (@lower h k D H).
  tauto.
Qed.

Print Assumptions weaken.
Print Assumptions query_pair.
Print Assumptions lower.
Print Assumptions optimum.
