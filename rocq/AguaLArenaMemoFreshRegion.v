(** Installing a record inside the actual memo region preserves global stamp
    bounds and the absence of live records above that region. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFreshMemory AguaLArenaMemoFreshFrame AguaLArenaMemoRecordBounds AguaLArenaMemoFreshObservations.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFreshMemory AguaLArenaMemoFreshFrame AguaLArenaMemoRecordBounds AguaLArenaMemoFreshObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreshRegion.
Local Opaque U W.
Lemma memo_storage_slot_small schema m j : U j<memoSlots schema m -> U j<4611686018427387904.
Proof.
  intro Inside;unfold memoSlots in Inside;pose proof (U_range (len64 m (tier0 (memoArray schema)))) as Range.
  assert (Limit:U (len64 m (tier0 (memoArray schema)))/4<4611686018427387904).
  { apply Z.div_lt_upper_bound;unfold wordModulus in *;lia. }
  lia.
Qed.
Theorem memo_fresh_region schema m slot key1 key2 value count :
  memoArray schema<>1%nat -> MemoRegionOK schema m -> InRegion (memoBase schema m) (memoCount schema m) slot ->
  MemoRegionOK schema (memoFreshMemory schema m slot (memoStamp schema m) key1 key2 value count).
Proof.
  intros Ctl Region Inside.
  destruct (memo_region_record_bounds schema m slot Region Inside) as [Slot Bounds].
  destruct (memo_fresh_layout schema m slot (memoStamp schema m) key1 key2 value count Ctl Slot)
    as [Stamp [Base [Count Slots]]].
  destruct (memo_fresh_here schema m slot (memoStamp schema m) key1 key2 value count Ctl Bounds)
    as [Here Keys].
  unfold MemoRegionOK;rewrite Stamp,Base,Count,Slots.
  destruct Region as [Region [Stamps [Above Header]]];split;[exact Region|split].
  - intros j Physical;destruct (eqb j slot) eqn:Same.
    + apply eqb_spec in Same;subst j;rewrite Here;lia.
    + apply eqb_false in Same.
      destruct (memo_fresh_elsewhere schema m slot (memoStamp schema m) key1 key2 value count j Ctl
        (proj2 Slot) (memo_storage_slot_small schema m j Physical) ltac:(congruence)) as [Observe Rest].
      rewrite Observe;exact (Stamps j Physical).
  - split.
    + intros j Beyond Physical.
      assert (Different:slot<>j) by (intro Equal;subst j;unfold InRegion in Inside;lia).
      destruct (memo_fresh_elsewhere schema m slot (memoStamp schema m) key1 key2 value count j Ctl
        (proj2 Slot) (memo_storage_slot_small schema m j Physical) Different) as [Observe Rest].
      rewrite Observe;exact (Above j Beyond Physical).
    + rewrite memo_fresh_header by (try assumption;lia);exact Header.
Qed.
Print Assumptions memo_fresh_region.
End AguaLArenaMemoFreshRegion.
