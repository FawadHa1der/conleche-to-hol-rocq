(** A miss installs a complete record. A hit writes only the value
    and uses the two keys certified by the successful probe. Bounds
    for the written and preserved records come from MemoRegionOK. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoFindFunction AguaLArenaMemoHitSlot
  AguaLArenaMemoMissSlot AguaLArenaMemoRecordBounds AguaLArenaMemoFreshMemory
  AguaLArenaMemoFreshFrame AguaLArenaMemoFreshObservations AguaLArenaMemoFreshRegion
  AguaLArenaMemoValueWrite AguaLPendingLevelMemo AguaLPendingLqSlots.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoFindFunction AguaLArenaMemoHitSlot
  AguaLArenaMemoMissSlot AguaLArenaMemoRecordBounds AguaLArenaMemoFreshMemory
  AguaLArenaMemoFreshFrame AguaLArenaMemoFreshObservations AguaLArenaMemoFreshRegion
  AguaLArenaMemoValueWrite AguaLPendingLevelMemo AguaLPendingLqSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLqFresh.

Lemma separate : memoArray schema <> 1%nat.
Proof. discriminate. Qed.

Local Opaque U W memoFindModel memoStamp memoBase memoCount memoSlotStamp
  memoKey1 memoKey2 memoValue memoFreshMemory memoSetValue X64Words.eqb.

(** The slot may come from an ordinary probe or from a probe after a
    table growth. The next occupancy counter is immaterial to provenance. *)
Lemma fresh_at m names levels z x y value slot count :
  Valid m names levels z ->
  New names levels z x y value ->
  InRegion (memoBase schema m) (memoCount schema m) slot ->
  Valid (memoFreshMemory schema m slot (memoStamp schema m) x y value count)
    names levels z.
Proof.
  intros [Region All] Write Inside.
  destruct (memo_region_record_bounds schema m slot Region Inside) as [Slot Bounds].
  destruct (memo_fresh_layout schema m slot (memoStamp schema m) x y value count
    separate Slot) as (Stamp & Base & Count & _).
  split.
  - exact (memo_fresh_region schema m slot x y value count separate Region Inside).
  - rewrite Stamp, Base, Count. intros j InRange Live.
    destruct (X64Words.eqb slot j) eqn:Same.
    + apply X64Words.eqb_spec in Same. subst j.
      destruct (memo_fresh_here schema m slot (memoStamp schema m) x y value count
        separate Bounds) as (_ & First & Second & Value).
      rewrite First, Second, Value. exact Write.
    + apply X64Words.eqb_false in Same.
      destruct (memo_region_record_bounds schema m j Region InRange) as [J _].
      destruct (memo_fresh_elsewhere schema m slot (memoStamp schema m) x y value count j
        separate (proj2 Slot) (proj2 J) Same) as (Epoch & First & Second & Value).
      rewrite Epoch in Live. rewrite First, Second, Value. exact (All j InRange Live).
Qed.

Theorem fresh m names levels z x y value slot steps count :
  Valid m names levels z ->
  New names levels z x y value ->
  memoFindModel schema m x y = [W 0;slot;steps] ->
  Valid (memoFreshMemory schema m slot (memoStamp schema m) x y value count)
    names levels z.
Proof.
  intros Before Write Miss.
  destruct (memo_model_miss_slot schema m x y slot steps (proj1 Before) Miss)
    as (_ & Inside & _).
  exact (fresh_at m names levels z x y value slot count Before Write Inside).
Qed.

Theorem hit m names levels z x y value slot steps :
  Valid m names levels z ->
  New names levels z x y value ->
  memoFindModel schema m x y = [W 1;slot;steps] ->
  Valid (memoSetValue schema m slot value) names levels z.
Proof.
  intros [Region All] Write Hit.
  destruct (memo_model_hit_slot schema m x y slot steps Region Hit)
    as (Inside & _ & First & Second).
  destruct (memo_region_record_bounds schema m slot Region Inside) as [Slot Bounds].
  destruct (memo_value_write_layout schema m slot value separate)
    as (Stamp & Base & Count & _).
  split.
  - exact (memo_value_write_region schema m slot value separate Region).
  - rewrite Stamp, Base, Count. intros j InRange Live.
    rewrite memo_value_write_stamp in Live.
    rewrite memo_value_write_key1, memo_value_write_key2.
    destruct (X64Words.eqb slot j) eqn:Same.
    + apply X64Words.eqb_spec in Same. subst j.
      rewrite First, Second, (memo_value_write_same schema m slot value (Bounds 3 ltac:(lia))).
      exact Write.
    + apply X64Words.eqb_false in Same.
      destruct (memo_region_record_bounds schema m j Region InRange) as [J _].
      rewrite (memo_value_write_other schema m slot value j (proj2 Slot) (proj2 J) Same).
      exact (All j InRange Live).
Qed.
End AguaLPendingLqFresh.
Print Assumptions
  AguaLPendingLqFresh.fresh_at
  AguaLPendingLqFresh.fresh
  AguaLPendingLqFresh.hit.
