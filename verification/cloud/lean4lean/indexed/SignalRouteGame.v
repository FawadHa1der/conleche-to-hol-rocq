(** The delayed reference blocks escape. Each single deletion
    enables either a missing marker or a missing signal charge. *)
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

From Joint Require Import SignalRoute SignalRouteBoard SignalRoutePay.

Lemma started h k xs j : j<=k ->
  live h k xs j=true <->
    (j=k /\ code h xs=repeat true h) \/ (j<k /\ 0<nth (h+j) xs 0).
Proof.
  intro le. destruct (Nat.eq_dec j k) as [->|ne].
  - rewrite opened. intuition lia.
  - unfold live. rewrite (proj2 (Nat.eqb_neq _ _) ne),Nat.ltb_lt. intuition lia.
Qed.

Lemma direct h k i j t : 0<h -> i<=k -> j<=k ->
  (live h k (line h k i t) j=true <-> j=i).
Proof.
  intros pos il jl. rewrite started by assumption.
  destruct (Nat.eq_dec i k) as [->|ne].
  - rewrite last. assert (all : code h (GuardSignal.ray h k t)=repeat true h).
    { apply GuardLimit.full. intros x lt. rewrite GuardSignal.blocks.
      destruct (Nat.ltb_spec x h);lia. }
    rewrite GuardSignal.blocks. destruct (Nat.ltb_spec (h+j) h),(Nat.eqb_spec (h+j) (h+k));
      intuition lia.
  - assert (partial : code h (line h k i t)<>repeat true h).
    { intro all. pose proof (proj1 (GuardLimit.full _ _) all 0 pos) as bad.
      rewrite side in bad by lia. destruct (Nat.eqb_spec 0 (h+i)),(Nat.eqb_spec 0 (h+k));lia. }
    rewrite side by lia. destruct (Nat.eqb_spec (h+j) (h+i)),(Nat.eqb_spec (h+j) (h+k));
      intuition lia.
Qed.

Lemma off h k : 0<h -> active h k []=false.
Proof.
  intro pos. destruct (active h k []) eqn:on;[|reflexivity].
  unfold active in on. apply existsb_exists in on as [j [mem e]]. apply all_ids in mem.
  rewrite started in e by assumption. destruct e as [[_ full]|[_ nz]].
  - pose proof (proj1 (GuardLimit.full _ _) full 0 pos). cbn in H. lia.
  - rewrite nth_overflow in nz by (cbn;lia). lia.
Qed.

Lemma zero h k C js : 0<h -> valid k js -> val [] (input h k C js)=0.
Proof.
  intros pos ok. rewrite price by assumption. fold (active h k []). rewrite off by assumption.
  pose proof (@peak_cap (h+k) [] 0 ltac:(intros;rewrite nth_overflow by (cbn;lia);lia)).
  rewrite nth_overflow by (cbn;lia). destruct (existsb _ _);lia.
Qed.

Lemma paid_all h k C : 0<h ->
  ~axes h k (base h k C) /\ ~routes h k (base h k C).
Proof.
  intro pos. split.
  - intros [i [lt none]]. pose proof (@peak_lower (h+k) (axis i) i lt) as price.
    unfold axis in *. rewrite slot,Nat.eqb_refl in price. rewrite paid in none.
    destruct (active _ _ _);lia.
  - intros [j [le free]]. unfold route in free. cbv zeta in free.
    set (m:=val (line h k j 0) (base h k C)) in free.
    assert (lit : active h k (line h k j (S m))=true).
    { apply (@choose h k _ j le). apply (@direct h k j j (S m) pos le le). reflexivity. }
    rewrite paid,lit,endpt in free. lia.
Qed.

Lemma tiny h k i t : val (line h k i t) (peak (h+k))<=1.
Proof.
  apply peak_cap. intros j lt. destruct (lt_dec i k).
  - rewrite side by lia. destruct (j=?h+i),(Nat.eqb_spec j (h+k));lia.
  - unfold line. rewrite (proj2 (Nat.ltb_ge i k) ltac:(lia)),GuardSignal.blocks.
    destruct (j<?h),(Nat.eqb_spec j (h+k));lia.
Qed.

Lemma give h k C i : 0<h -> i<=k -> route h k i (erase h k C i).
Proof.
  intros pos le. apply constant.
  assert (fixed : forall t, val (line h k i t) (erase h k C i)=
    Nat.max (val (line h k i t) (peak (h+k))) C).
  { intro t. unfold erase. rewrite price by apply ok_rest. fold (active h k (line h k i t)).
    rewrite (@choose h k _ i le (proj2 (@direct h k i i t pos le le) eq_refl)).
    destruct (existsb _ _) eqn:e;[|lia].
    apply existsb_exists in e as [j [mem on]]. apply rest in mem as [small ne].
    apply (@direct h k i j t pos le small) in on. contradiction. }
  intro t. rewrite !fixed. f_equal.
  apply (@SharedLevel.same_eval (h+k));[intros;apply SignalRoute.fixed;lia|].
  exact (proj1 (@SupportWeight.formed (h+k) (h+k) VLZero (le_n _) I)).
Qed.

Lemma free_marker h k C i : i<h -> axes h k (mute h k C i).
Proof.
  intro marker. exists i. split;[lia|].
  assert (empty : forall d,val (axis i) (other d i)=0).
  { induction d as [|d ih];[reflexivity|]. cbn [other].
    destruct (Nat.eqb_spec d i) as [->|ne];[assumption|]. cbn [vlevel_eval].
    unfold axis in *. rewrite ih,slot,(proj2 (Nat.eqb_neq d i) ne). reflexivity. }
  unfold mute. cbn [vlevel_eval]. now rewrite empty.
Qed.

Lemma allowed h k C i : 0<h -> i<width h k ->
  vlevel_wf (width h k) (edit h k C i) /\ val [] (edit h k C i)=0 /\
  (axes h k (edit h k C i) \/ routes h k (edit h k C i)).
Proof.
  intros pos small. unfold edit. destruct (Nat.ltb_spec i h) as [lt|ge].
  - split;[split;[apply scoped,ok|apply WinnerPeak.scoped;unfold width;lia]|]. split.
    + unfold mute. cbn [vlevel_eval].
      pose proof (proj1 (WinnerPeak.bounds (h+k) i [])).
      pose proof (@peak_cap (h+k) [] 0 ltac:(intros;rewrite nth_overflow by (cbn;lia);lia)).
      assert (emp : val [] (other (h+k) i)=0) by lia. now rewrite emp.
    + left. now apply free_marker.
  - split;[apply scoped,ok_rest|]. split;[apply zero;[assumption|apply ok_rest]|].
    unfold width in small. right. exists (i-h). split;[lia|apply give;lia].
Qed.

Print Assumptions direct.
Print Assumptions zero.
Print Assumptions paid_all.
Print Assumptions give.
Print Assumptions free_marker.
Print Assumptions allowed.
