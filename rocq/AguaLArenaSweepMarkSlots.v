(** Marking a live source preserves its node/key classification and extends
    exactly the two deferred ranges used by the pinned sweep. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStackFrames AguaLArenaSlots AguaLArenaGrowUpModel
  AguaLArenaGrowSweepModel AguaLArenaGrowMarks AguaLArenaGrowthValues AguaLArenaGrowthGeometry
  AguaLArenaGrowthReads AguaLArenaReinsertInvariant AguaLArenaRehashRangesInvariant AguaLArenaSweepKeep AguaLArenaSweepMarkRanges.
Import X64Words AguaL AguaLStackFrames AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel
  AguaLArenaGrowMarks AguaLArenaGrowthValues AguaLArenaGrowthGeometry AguaLArenaGrowthReads
  AguaLArenaReinsertInvariant AguaLArenaRehashRangesInvariant AguaLArenaSweepKeep AguaLArenaSweepMarkRanges.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepMarkSlots.
Theorem mark_slot_widen a ob oldn bt c KP ranges m i j : U i<=U j ->
  RawSlotOK a ob (rangeA1 ranges) bt c KP (InSecond ranges) m (rangeA0 ranges) j ->
  RawSlotOK a ob (rangeA1 (addMark oldn i ranges)) bt c KP (InSecond (addMark oldn i ranges))
    m (rangeA0 (addMark oldn i ranges)) j.
Proof.
  intros Lower Slot; destruct Slot as [Free|[Live|[Marked [Value [Bound [Key Range]]]]]];
    [left; exact Free|right; left; exact Live|].
  right; right; repeat split; try assumption; apply add_mark_preserves; assumption.
Qed.
Theorem marked_source_slot a ob n oldn bt c KP ranges m i x : RawLayout a ob n m -> U i<U n -> U i<U oldn ->
  U bt+U c+1<halfModulus -> U x<U c -> KP x (sweepKey a ob i m) ->
  (rangeA1 ranges=W 0 \/ U i<U (rangeA1 ranges)) -> (rangeB1 ranges=W 0 \/ U i<U (rangeB1 ranges)) ->
  RawSlotOK a ob (rangeA1 (addMark oldn i ranges)) bt c KP (InSecond (addMark oldn i ranges))
    (set64 m a (rawAddress ob i) (add (nodeWord bt x) markWord)) (rangeA0 (addMark oldn i ranges)) i.
Proof.
  intros Layout I OldI Bound X Key A B; unfold RawSlotOK.
  rewrite (raw_value_set_value a ob n m i i (add (nodeWord bt x) markWord) Layout I I),
    (raw_key_set_value a ob n m i i (add (nodeWord bt x) markWord) Layout I I),eqb_refl,add_sub_restore.
  right; right; split; [apply node_word_marked with c; assumption|]; split.
  - exact (proj1 (node_word_live bt c x Bound X)).
  - split; [rewrite (node_word_value bt c x Bound X); lia|]; split.
    + rewrite (node_index_exact bt c x Bound X); exact Key.
    + apply add_mark_contains; assumption.
Qed.
Print Assumptions marked_source_slot.
End AguaLArenaSweepMarkSlots.
