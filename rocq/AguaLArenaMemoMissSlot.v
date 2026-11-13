(** The actual finite miss yields an in-region free record and the complete
    live probe prefix required to justify inserting its logical binding. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoProbeHit AguaLArenaMemoProbeMiss AguaLArenaMemoLogicalHit AguaLArenaMemoFindFunction.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoProbeHit AguaLArenaMemoProbeMiss AguaLArenaMemoLogicalHit AguaLArenaMemoFindFunction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoMissSlot.
Local Opaque U W add mul eqb getD.
Theorem memo_run_region schema m k1 k2 distance : MemoRegionOK schema m -> 0<U (memoCount schema m) ->
  InRegion (memoBase schema m) (memoCount schema m)
    (memoRun (memoBase schema m) (memoCount schema m) k1 k2 distance).
Proof.
  intros Region Positive;unfold memoRun;apply memo_region_offset;[exact Region|apply walk_bounded,memo_home_bounded;exact Positive].
Qed.
Theorem memo_model_miss_slot schema m k1 k2 slot steps :
  MemoRegionOK schema m -> memoFindModel schema m k1 k2=[W 0;slot;steps] ->
  0<U (memoCount schema m) /\ InRegion (memoBase schema m) (memoCount schema m) slot /\
  memoSlotStamp schema m slot<>memoStamp schema m /\ exists distance,
    slot=memoRun (memoBase schema m) (memoCount schema m) k1 k2 distance /\
    forall earlier,(earlier<distance)%nat ->
      memoSlotStamp schema m (memoRun (memoBase schema m) (memoCount schema m) k1 k2 earlier)=memoStamp schema m.
Proof.
  intros Region Miss.
  assert (Positive:0<U (memoCount schema m)).
  { pose proof (U_range (memoCount schema m)) as Range.
    destruct (Z.eq_dec (U (memoCount schema m)) 0) as [Zero|NotZero];[|lia].
    unfold memoFindModel in Miss;rewrite memo_probe_full in Miss;[discriminate|rewrite Zero,zero_unsigned;lia]. }
  unfold memoFindModel in Miss.
  destruct (memo_probe_miss_path (words m (tier0 (memoArray schema))) k1 k2 (memoStamp schema m)
    (memoBase schema m) (memoCount schema m) (memoHome k1 k2 (memoCount schema m)) (W 0) slot steps Miss)
    as [distance [Slot [Free Path]]].
  change (slot=memoRun (memoBase schema m) (memoCount schema m) k1 k2 distance) in Slot.
  split;[exact Positive|split;[rewrite Slot;apply memo_run_region;assumption|]].
  unfold memoProbeWord in Free;rewrite add_zero in Free.
  split;[rewrite Slot;exact Free|exists distance;split;[exact Slot|]].
  intros earlier Before;specialize (Path earlier Before);destruct Path as [Live Rest].
  unfold memoProbeWord in Live;rewrite add_zero in Live;exact Live.
Qed.
Print Assumptions memo_model_miss_slot.
End AguaLArenaMemoMissSlot.
