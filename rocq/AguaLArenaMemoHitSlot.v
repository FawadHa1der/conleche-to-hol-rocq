(** The actual finder hit supplies the physical region membership, epoch and
    key observations needed to justify an update of that same slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoProbe AguaLArenaMemoProbeHit
  AguaLArenaMemoLogicalHit AguaLArenaMemoFindFunction.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoProbe AguaLArenaMemoProbeHit
  AguaLArenaMemoLogicalHit AguaLArenaMemoFindFunction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoHitSlot.
Local Opaque U W add mul eqb getD.
Theorem memo_model_hit_slot schema m k1 k2 slot steps :
  MemoRegionOK schema m -> memoFindModel schema m k1 k2=[W 1;slot;steps] ->
  InRegion (memoBase schema m) (memoCount schema m) slot /\
  memoSlotStamp schema m slot=memoStamp schema m /\
  memoKey1 schema m slot=k1 /\ memoKey2 schema m slot=k2.
Proof.
  intros Region Hit.
  assert (Positive:0<U (memoCount schema m)).
  { pose proof (U_range (memoCount schema m)) as Range.
    destruct (Z.eq_dec (U (memoCount schema m)) 0) as [Zero|NotZero];[|lia].
    unfold memoFindModel in Hit;rewrite memo_probe_full in Hit;[discriminate|rewrite Zero,zero_unsigned;lia]. }
  unfold memoFindModel in Hit.
  destruct (memo_probe_hit (words m (tier0 (memoArray schema))) k1 k2 (memoStamp schema m)
    (memoBase schema m) (memoCount schema m) (memoHome k1 k2 (memoCount schema m)) (W 0) slot steps
    (memo_home_bounded k1 k2 (memoCount schema m) Positive) Hit)
    as [j [Index [Slot [Depth [Live [Key1 Key2]]]]]].
  subst slot;split;[exact (memo_region_offset schema m j Region Index)|].
  unfold memoProbeWord in Live;rewrite add_zero in Live.
  exact (conj Live (conj Key1 Key2)).
Qed.
Print Assumptions memo_model_hit_slot.
End AguaLArenaMemoHitSlot.
