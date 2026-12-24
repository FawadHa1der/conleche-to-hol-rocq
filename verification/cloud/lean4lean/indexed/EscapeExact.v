(** Exact worst-case adaptive query complexity for all dimensions.
    A single marker makes its own line available. When the signal
    alone is silent this line subsumes the marker axis. *)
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

From Joint Require Import SignalRouteLower EscapeLock.

From Joint Require Import EscapePrice.

From Joint Require Import EscapeRow.

From Joint Require Import EscapePack.

From Joint Require Import EscapeQuiet EscapeLoud.

From Joint Require EscapeFork.
Import SignalRouteFast.


From Joint Require Import EscapeZero.

Lemma single_off k u : val (axis (1+k)) u=0 ->
  (axes 1 k u \/ routes 1 k u <-> free_line 1 k (S k) u).
Proof.
  intro off. rewrite signal_off by assumption. split;[|auto].
  intros [[i [lt zero]]|free];[|assumption].
  assert (i=0) by lia. subst. exists k. split;[lia|].
  apply constant. intro t. rewrite !last.
  assert (e:forall z,GuardSignal.ray 1 k z=line 0 (S k) 0 z).
  { intro z. unfold line. cbn. now rewrite Nat.sub_0_r. }
  rewrite !e.
  now rewrite !pair_zero by (try lia;assumption).
Qed.

Definition padded d :=
  check_axes d (fun b=>query [] (fun _=>stop b)) false.
Lemma pad d u : run (padded d) u=true <-> any_axis d u.
Proof.
  unfold padded. rewrite (@scan d 1 (fun b=>query [] (fun _=>stop b)) u False ltac:(intro;cbn;tauto)).
  intuition discriminate.
Qed.

Theorem one_marker k : 0<k -> optimum 1 k (k+3).
Proof.
  intro outside. split.
  - intros n a.
    apply (@EscapeFork.lower 1 k 0 n a);[lia|assumption|split;lia].
  - replace (k+3) with (S (S k+1)) by lia.
    assert (low:exists b:machine (S k+1),forall u,val (axis (1+k)) u=0 ->
      (run b u=true <-> axes 1 k u \/ routes 1 k u)).
    { replace (S k+1) with (S (S k)) by lia.
      exists (query (repeat 1 (width 1 k)) (fun m=>lines 1 k m (S k) false)).
      intros u off. rewrite single_off by assumption. cbn [run].
      change (run (lines 1 k (ceiling 1 k u) (S k) false) u=true <-> free_line 1 k (S k) u).
      rewrite lines_ok. intuition discriminate. }
    destruct low as [b low].
    exists (query (axis (1+k)) (fun z=>if z=?0 then b else padded (S k))).
    intros u wf zero. rewrite (@SignalRoute.exact 1 k u wf zero). cbn [run].
    destruct (Nat.eqb_spec (val (axis (1+k)) u) 0) as [off|on].
    + now apply low.
    + rewrite pad. pose proof (@signal_on 1 k u zero ltac:(lia)).
      change (axes 1 k u <-> axes 1 k u \/ routes 1 k u). tauto.
Qed.

Theorem isolated : optimum 1 0 2.
Proof.
  split.
  - intros n a ok. destruct (@acquire 1 0 n a) as [p fixed].
    pose proof (@quiet_cover 1 0 n a p 0 ltac:(lia) ltac:(split;lia) ok fixed) as hit.
    pose proof (@tag_apart 1 0 p 0 ltac:(split;lia)) as dis.
    rewrite <-(HiddenCount.size a (quiet 1 0 p)).
    rewrite <-(@length_seq 2 0) at 1.
    apply (@WinnerCount.pack _ _ (tag 1 0 p 0) _ (seq_NoDup _ _)).
    + intros i j xs il jl. apply in_seq in il,jl. apply dis;lia.
    + intros i il. apply in_seq in il. apply hit;lia.
  - exists (query (axis 0) (fun m=>SignalRouteTest.resume 1 0 m (m=?0))).
    intros u wf zero. rewrite (@SignalRoute.exact 1 0 u wf zero). cbn [run].
    rewrite (@SignalRouteTest.resumed 1 0 u _ _ eq_refl),Nat.eqb_eq.
    unfold axes,routes. split.
    + intros [hit|hit];[left|right];exists 0;split;auto.
    + intros [[i [lt hit]]|[i [lt hit]]];assert (i=0) by lia;subst;auto.
Qed.

Definition cost h k :=
  match h,k with
  | 0,_=>S k
  | 1,0=>2
  | 1,S _=>k+3
  | _,0=>h+2
  | _,S _=>h+k+3
  end.

Theorem exact h k : optimum h k (cost h k).
Proof.
  destruct h as [|[|h]],k as [|k].
  - apply no_marker.
  - apply no_marker.
  - apply isolated.
  - apply one_marker;lia.
  - apply SignalRouteLower.exact_empty;lia.
  - apply EscapeFork.many_markers;lia.
Qed.

Print Assumptions single_off.
Print Assumptions pad.
Print Assumptions one_marker.
Print Assumptions isolated.
Print Assumptions exact.
