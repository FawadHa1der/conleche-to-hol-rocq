(** Successful stamped-memo probe hits recover values from the existing
    full logical memo relation, using its physical region and key invariants. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoProbe AguaLArenaMemoProbeHit AguaLArenaMemoFindFunction.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoProbe AguaLArenaMemoProbeHit AguaLArenaMemoFindFunction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoLogicalHit.
Local Opaque U W add mul eqb getD.
Lemma memo_region_offset schema m j : MemoRegionOK schema m -> U j<U (memoCount schema m) ->
  InRegion (memoBase schema m) (memoCount schema m) (add (memoBase schema m) j).
Proof.
  intros [Region _] Index;destruct Region as [Zero|[Base End]].
  - pose proof (U_range j);lia.
  - pose proof (U_range j) as J;pose proof (U_range (memoBase schema m)) as B.
    pose proof (U_range (len64 m (tier0 (memoArray schema)))) as L.
    assert (Limit:U (len64 m (tier0 (memoArray schema)))/4<wordModulus).
    { apply Z.div_lt_upper_bound;unfold wordModulus in *;lia. }
    unfold memoSlots in End;unfold InRegion;rewrite add_unsigned,Z.mod_small;unfold wordModulus in *;lia.
Qed.
Theorem memo_model_hit K V schema codec VR m f k1 k2 slot steps :
  MemoRelation K V schema codec VR m f -> k1<>tombstone ->
  memoFindModel schema m k1 k2=[W 1;slot;steps] ->
  exists v,f (decodeKey K codec k1 k2)=Some v /\ VR m (memoValue schema m slot) v.
Proof.
  intros [Room [Stamp [Region [Slots Rest]]]] Allowed Hit.
  assert (Positive:0<U (memoCount schema m)).
  { pose proof (U_range (memoCount schema m)) as Range.
    destruct (Z.eq_dec (U (memoCount schema m)) 0) as [Zero|NotZero];[|lia].
    unfold memoFindModel in Hit;rewrite memo_probe_full in Hit;[discriminate|rewrite Zero,zero_unsigned;lia]. }
  unfold memoFindModel in Hit.
  destruct (memo_probe_hit (words m (tier0 (memoArray schema))) k1 k2 (memoStamp schema m)
    (memoBase schema m) (memoCount schema m) (memoHome k1 k2 (memoCount schema m)) (W 0) slot steps
    (memo_home_bounded k1 k2 (memoCount schema m) Positive) Hit)
    as [j [Index [Slot [Depth [Live [Key1 Key2]]]]]].
  subst slot;assert (Inside:=memo_region_offset schema m j Region Index).
  change (memoKey1 schema m (add (memoBase schema m) j)=k1) in Key1.
  change (memoKey2 schema m (add (memoBase schema m) j)=k2) in Key2.
  unfold memoProbeWord in Live;rewrite add_zero in Live.
  change (memoSlotStamp schema m (add (memoBase schema m) j)=memoStamp schema m) in Live.
  destruct (Slots (add (memoBase schema m) j) Inside Live ltac:(rewrite Key1;exact Allowed)) as [Valid [value [Found Value]]].
  exists value;split;[rewrite Key1,Key2 in Found;exact Found|exact Value].
Qed.
Print Assumptions memo_model_hit.
End AguaLArenaMemoLogicalHit.
