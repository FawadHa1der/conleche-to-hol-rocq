(** Local demand on every exterior support. On the full outside block
    we need only the ordinary edit argument. A spare outside slot
    permits the stronger high cut, even when all markers are active. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SparseGate SparseQueries SupportWeight WinnerPeak
  WinnerFocus WinnerCount WindowCount WindowGuard MarkerCount MarkerWorld MarkerModel FlatList.
From Joint Require WinnerLower DeepLower PeakCount WindowExactCount MenuMasks OutsidePack.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.

Lemma occupied h k w : length w=width h k -> PeakCount.live h k w ->
  exists i,In i (positions w).
Proof.
  intros len live. destruct (positions w) as [|i l] eqn:e;[|exists i;now left].
  pose proof (WinnerFocus.number w) as zero. rewrite e in zero.
  apply eq_sym in zero. apply (proj1 (proj2 (SupportWeight.sizes w))) in zero.
  rewrite len in zero. exfalso. apply live. rewrite zero. cbn [width repeat List.tl].
  rewrite Nat.add_comm,repeat_app. apply WindowExact.split_first,repeat_length.
Qed.

Section Demand.
Variables (h k D:nat) (qs:list (list nat)) (read:list nat->bool).
Hypotheses (pos:0<h) (depth:S (S (width h k))<=D) (ok:works h k D qs read).
Local Abbreviation d := (width h k).

Lemma ordinary w : length w=d -> window h k w ->
  weight w<=length (OutsidePack.rows h k qs w).
Proof.
  intros len win. rewrite <-WinnerFocus.number.
  apply (@WinnerCount.pack nat (list nat)
    (fun i xs=>val xs (other d i)<val xs (peak d)) (positions w)).
  - apply WinnerFocus.fresh.
  - intros i r xs _ _ a b. exact (@WinnerLower.unique d i r xs a b).
  - intros i mem.
    assert (tag:In (true,(w,i)) (MarkerCount.tickets h k)).
    { apply MarkerCount.listed. apply WindowExactCount.listed. auto. }
    destruct (@DeepLower.ordinary h k D qs read pos ltac:(lia) ok _ tag)
      as (xs & inq & seen).
    apply MarkerModel.exterior in seen as [shape won].
    exists xs. split;[|assumption]. unfold OutsidePack.rows. rewrite filter_In.
    split;[assumption|]. unfold OutsidePack.on_mask. destruct (list_eq_dec _ _ _);congruence.
Qed.

Theorem per_mask w : In w (MenuMasks.masks h k) ->
  MenuMasks.fee h k w<=length (OutsidePack.rows h k qs w).
Proof.
  rewrite MenuMasks.member. intros (len & live & ordinary_or_spare).
  unfold MenuMasks.fee. destruct (MenuMasks.mixed h k w) eqn:test.
  - rewrite MenuMasks.mix in test. destruct test as [missing absent].
    destruct (@MenuMasks.spare h k w len missing) as (j & lt & off).
    destruct (@occupied h k w len live) as [i mem].
    rewrite Nat.add_1_r. apply (@OutsidePack.surcharge h k D qs read w j pos depth ok lt off i).
    apply WindowExactCount.listed. unfold window,PeakCount.live in *. auto.
  - rewrite Nat.add_0_r. destruct ordinary_or_spare as [absent|missing].
    + apply ordinary;[assumption|now split].
    + destruct (@MenuMasks.spare h k w len missing) as (j & lt & off).
      eapply Nat.le_trans;[exact (@OutsidePack.winners h k D qs read w j pos depth ok lt off len live)|].
      pose proof (filter_length (OutsidePack.high h k w) (OutsidePack.rows h k qs w)). lia.
Qed.
End Demand.

Print Assumptions occupied.
Print Assumptions ordinary.
Print Assumptions per_mask.
