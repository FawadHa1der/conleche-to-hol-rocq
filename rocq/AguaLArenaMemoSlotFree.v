(** The actual free-slot probe supplies an in-region nonlive record and its
    complete live collision prefix, independently of the installed header. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoProbeMiss
  AguaLArenaMemoRehashModel AguaLArenaMemoGrowBounds AguaLArenaMemoRange.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoProbeMiss
  AguaLArenaMemoRehashModel AguaLArenaMemoGrowBounds AguaLArenaMemoRange.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoSlotFree.
Local Opaque U W add mul eqb getD.
Theorem memo_slot_free schema m epoch base count key1 key2 slot steps :
  MemoRange (memoArray schema) m base count ->
  memoSlotProbe (memoArray schema) m key1 key2 epoch base count=[W 0;slot;steps] ->
  InRegion base count slot /\ memoSlotStamp schema m slot<>epoch /\
  exists distance,slot=memoRun base count key1 key2 distance /\
    forall earlier,(earlier<distance)%nat -> memoSlotStamp schema m (memoRun base count key1 key2 earlier)=epoch.
Proof.
  intros Range Miss;unfold memoSlotProbe in Miss.
  destruct (memo_probe_miss_path (words m (tier0 (memoArray schema))) key1 key2 epoch base count
    (memoHome key1 key2 count) (W 0) slot steps Miss) as [distance [Slot [Free Path]]].
  change (slot=memoRun base count key1 key2 distance) in Slot.
  split;[rewrite Slot;apply (memo_range_run (memoArray schema) m);exact Range|].
  unfold memoProbeWord in Free;rewrite add_zero in Free.
  split;[rewrite Slot;exact Free|exists distance;split;[exact Slot|]].
  intros earlier Before;specialize (Path earlier Before);destruct Path as [Live Rest].
  unfold memoProbeWord in Live;rewrite add_zero in Live;exact Live.
Qed.
Print Assumptions memo_slot_free.
End AguaLArenaMemoSlotFree.
