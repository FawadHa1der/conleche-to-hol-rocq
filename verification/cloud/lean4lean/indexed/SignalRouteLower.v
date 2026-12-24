(** Follow the path on the unrestricted peak, then choose the
    threshold above its signal readings. Somewhere the adaptive
    machine must learn about this price. That query cannot distinguish
    the priced reference from any of its single deletions. *)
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

From Joint Require Import SignalRoute SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require SignalRouteTest SignalRouteFast.

Definition solves h k n (a:machine n) :=
  forall u, vlevel_wf (width h k) u -> val [] u=0 ->
    (run a u=true <-> escapes (fun _=>u) [(nameF,out h k)]).

Lemma first n (a:machine n) f g : run a f<>run a g ->
  exists xs, In xs (transcript a f) /\ In xs (transcript a g) /\ val xs f<>val xs g.
Proof.
  induction a as [b|n xs next ih];cbn [run transcript];[tauto|].
  destruct (Nat.eq_dec (val xs f) (val xs g)) as [same|diff].
  - rewrite same. intro ne. destruct (ih _ ne) as [ys [x [y e]]]. exists ys. split;[now right|]. split;[now right|assumption].
  - intro. exists xs. split;[now left|]. split;[now left|assumption].
Qed.

Lemma cap qs i : exists C,forall xs,In xs qs -> nth i xs 0<=C.
Proof.
  induction qs as [|xs qs [C ok]];[exists 0;intros xs []|].
  exists (Nat.max C (nth i xs 0)). intros ys [<-|hit];[lia|specialize (ok ys hit);lia].
Qed.

Lemma unpriced h k n (a:machine n) : solves h k a -> run a (peak (h+k))=true.
Proof.
  intro ok.
  pose proof (proj1 (@SupportWeight.formed (width h k) (h+k) VLZero
    ltac:(unfold width;lia) I)) as wf.
  assert (origin : val [] (peak (h+k))=0).
  { apply Nat.le_0_r,peak_cap. intros. rewrite nth_overflow by (cbn;lia). lia. }
  apply (ok _ wf origin). apply (@SignalRoute.exact h k _ wf origin).
  right. exists k. split;[lia|]. apply constant.
  intro t. apply (@SharedLevel.same_eval (h+k));[intros;apply SignalRoute.fixed;lia|].
  exact (proj1 (@SupportWeight.formed (h+k) (h+k) VLZero (le_n _) I)).
Qed.

Lemma charged h k n (a:machine n) C : 0<h -> solves h k a -> run a (base h k C)<>true.
Proof.
  intros pos ok. pose proof (@scoped h k C _ (@SignalRouteBoard.ok k)) as wf.
  pose proof (@zero h k C _ pos (@SignalRouteBoard.ok k)) as origin.
  unfold base. rewrite (ok _ wf origin),(@SignalRoute.exact h k _ wf origin).
  exact (fun impossible=>or_ind (proj1 (@paid_all h k C pos)) (proj2 (@paid_all h k C pos)) impossible).
Qed.

Lemma deletions h k n (a:machine n) C i :
  0<h -> solves h k a -> i<width h k -> run a (edit h k C i)=true.
Proof.
  intros pos ok small.
  destruct (@allowed h k C i pos small) as [wf [origin yes]].
  now rewrite (ok _ wf origin),(@SignalRoute.exact h k _ wf origin).
Qed.

Theorem lower h k n (a:machine n) : 1<h -> solves h k a -> h+k+2<=n.
Proof.
  intros many ok. assert (pos : 0<h) by lia.
  destruct (cap (transcript a (peak (h+k))) (h+k)) as [C hi].
  pose proof (@charged h k n a C pos ok) as no.
  destruct (@first n a (base h k C) (peak (h+k)) ltac:(rewrite (unpriced ok);assumption))
    as (xs & left & right & diff).
  pose proof (@opening h k C xs many diff (hi xs right)) as unused.
  destruct (in_split _ _ left) as [l [r path]].
  assert (room : length (seq 0 (width h k))<=length (l++r)).
  { apply (@WinnerCount.pack _ _
      (fun i ys=>val ys (edit h k C i)<>val ys (base h k C))
      (seq 0 (width h k)) (seq_NoDup _ _)).
    - intros i j ys m p. apply in_seq in m,p. apply unique;lia.
    - intros i m. apply in_seq in m. assert (small : i<width h k) by lia.
      pose proof (@deletions h k n a C i pos ok small) as yes.
      destruct (@HiddenCount.separate n a (base h k C) (edit h k C i) ltac:(congruence))
        as [ys [mem e]].
      exists ys. split;[|assumption].
      rewrite path,in_app_iff in mem. rewrite in_app_iff. destruct mem as [hit|[<-|hit]];auto.
      exfalso. exact (e (unused i small)). }
  pose proof (HiddenCount.size a (base h k C)) as size.
  rewrite path,length_app in size. cbn [length] in size.
  rewrite length_seq,length_app in room. unfold width in *. lia.
Qed.

Theorem bounds h k : 1<h ->
  (forall n (a:machine n), solves h k a -> h+k+2<=n) /\
  exists a:machine (h+k+3), solves h k a.
Proof.
  intro many. split;[intros n a;now apply lower|].
  exact (SignalRouteFast.cost h k).
Qed.

Theorem exact_empty h : 1<h ->
  (forall n (a:machine n), solves h 0 a -> h+2<=n) /\
  exists a:machine (h+2), solves h 0 a.
Proof.
  intro many. split.
  - intros n a ok. pose proof (lower many ok). lia.
  - pose proof (SignalRouteTest.machine_cost h 0) as upper.
    replace (h+2*0+2) with (h+2) in upper by lia. exact upper.
Qed.

Print Assumptions first.
Print Assumptions unpriced.
Print Assumptions charged.
Print Assumptions deletions.
Print Assumptions lower.
Print Assumptions bounds.
Print Assumptions exact_empty.
