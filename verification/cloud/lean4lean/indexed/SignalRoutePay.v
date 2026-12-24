(** Exact supports of disagreement with the delayed reference. *)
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

From Joint Require Import SignalRoute SignalRouteBoard.

Definition active h k xs := existsb (live h k xs) (ids k).

Lemma choose h k xs j : j<=k -> live h k xs j=true -> active h k xs=true.
Proof.
  intros le on. unfold active. apply existsb_exists. exists j. now rewrite all_ids.
Qed.

Lemma paid h k C xs :
  val xs (base h k C)=
  if active h k xs then Nat.max (Nat.max (val xs (peak (h+k))) C) (nth (h+k) xs 0)
  else val xs (peak (h+k)).
Proof.
  unfold base,active. rewrite price by apply ok. destruct (existsb _ _);lia.
Qed.

Lemma unseen h k C i xs :
  val xs (erase h k C i)<>val xs (base h k C) ->
  active h k xs=true /\ C<nth (h+k) xs 0 /\
  forall j, j<=k -> live h k xs j=true -> j=i.
Proof.
  unfold erase. rewrite price by apply ok_rest. fold (active h k xs). rewrite paid.
  destruct (existsb (live h k xs) (clear k i)) eqn:seen.
  - apply existsb_exists in seen as [j [m hit]].
    apply rest in m as [le ne]. rewrite (@choose h k xs j le hit). lia.
  - destruct (active h k xs) eqn:e;[|lia].
    intro diff. split;[reflexivity|]. split;[lia|]. intros j le on.
    destruct (Nat.eq_dec j i);[assumption|].
    assert (yes : existsb (live h k xs) (clear k i)=true).
    { apply existsb_exists. exists j. rewrite rest. auto. }
    congruence.
Qed.

Lemma isolated h k t i j : 1<h -> i<h -> j<=k -> live h k (spike i t) j=false.
Proof.
  intros many marker le. destruct (Nat.eq_dec j k) as [->|ne].
  - destruct (live _ _ _ _) eqn:e;[|reflexivity].
    apply opened in e. pose proof (proj1 (GuardLimit.full _ _) e) as live_all.
    pose proof (live_all 0 ltac:(lia)) as a. pose proof (live_all 1 many) as b.
    rewrite slot in a,b. destruct (Nat.eqb_spec 0 i),(Nat.eqb_spec 1 i);lia.
  - unfold live. rewrite (proj2 (Nat.eqb_neq _ _) ne),slot.
    destruct (Nat.eqb_spec (h+j) i);[lia|reflexivity].
Qed.

Lemma solitary h k xs i : 1<h -> i<h -> val xs (other (h+k) i)=0 ->
  active h k xs=false.
Proof.
  intros many marker zero. destruct (active h k xs) eqn:hit;[|reflexivity].
  unfold active in hit. apply existsb_exists in hit as [j [mem lit]]. apply all_ids in mem.
  assert (alone : forall q,q<h+k -> q<>i -> nth q xs 0=0).
  { intros q lt ne. pose proof (@included (h+k) i q xs lt ne). lia. }
  destruct (Nat.eq_dec j k) as [->|ne].
  - apply opened in lit. pose proof (proj1 (GuardLimit.full _ _) lit) as all.
    destruct (Nat.eq_dec 0 i) as [eq|ne].
    + pose proof (alone 1 ltac:(lia) ltac:(lia)). specialize (all 1 many). lia.
    + pose proof (alone 0 ltac:(lia) ne). specialize (all 0 ltac:(lia)). lia.
  - unfold live in lit. rewrite (proj2 (Nat.eqb_neq _ _) ne) in lit.
    apply Nat.ltb_lt in lit. specialize (alone (h+j) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma muted h k C i xs : 1<h -> i<h ->
  val xs (mute h k C i)<>val xs (base h k C) ->
  active h k xs=false /\ val xs (other (h+k) i)<val xs (peak (h+k)).
Proof.
  intros many marker. unfold mute. cbn [vlevel_eval]. rewrite paid.
  pose proof (proj1 (WinnerPeak.bounds (h+k) i xs)).
  unfold vlevel_imax_nat.
  destruct (Nat.eq_dec (val xs (other (h+k) i)) 0) as [zero|nz].
  - rewrite (@solitary h k xs i many marker zero),zero. lia.
  - destruct (val xs (other (h+k) i));destruct (active h k xs);lia.
Qed.

Definition edit h k C i :=
  if i <? h then mute h k C i else erase h k C (i-h).

Theorem unique h k C xs i j : 1<h -> i<width h k -> j<width h k ->
  val xs (edit h k C i)<>val xs (base h k C) ->
  val xs (edit h k C j)<>val xs (base h k C) -> i=j.
Proof.
  intros many il jl. unfold edit. destruct (Nat.ltb_spec i h),(Nat.ltb_spec j h);intros a b.
  - apply muted in a,b;try lia. exact (@WinnerLower.unique _ _ _ _ (proj2 a) (proj2 b)).
  - apply muted in a;try lia. apply unseen in b. congruence || (destruct a,b;congruence).
  - apply muted in b;try lia. apply unseen in a. destruct a,b;congruence.
  - apply unseen in a as [on [_ left]],b as [_ [_ right]].
    unfold active in on. apply existsb_exists in on as [r [hit yes]]. apply all_ids in hit.
    specialize (left r hit yes). specialize (right r hit yes). lia.
Qed.

Theorem opening h k C xs : 1<h -> val xs (base h k C)<>val xs (peak (h+k)) ->
  nth (h+k) xs 0<=C -> forall i, i<width h k ->
  val xs (edit h k C i)=val xs (base h k C).
Proof.
  intros many diff low i il. rewrite paid in diff.
  destruct (active h k xs) eqn:on;[|contradiction].
  unfold edit. destruct (Nat.eq_dec (val xs (if i <? h then mute h k C i else erase h k C (i-h)))
      (val xs (base h k C))) as [same|ne];[assumption|].
  destruct (Nat.ltb_spec i h).
  - apply muted in ne as [off _];congruence || lia.
  - apply unseen in ne as [_ [big _]]. lia.
Qed.

Print Assumptions paid.
Print Assumptions unseen.
Print Assumptions solitary.
Print Assumptions muted.
Print Assumptions unique.
Print Assumptions opening.
