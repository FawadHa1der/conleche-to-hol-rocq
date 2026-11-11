(** Complete logical sweep and reinsertion from a cleared doubled table.
    All mutation stages are proved; only the original cleared-table facts
    remain to be supplied by the header/zeroing bridge. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowMarks AguaLArenaGrowUpModel
  AguaLArenaGrowthFrame AguaLArenaGrowthValues AguaLArenaGrowthGeometry AguaLArenaGrowthFinished
  AguaLArenaGrowSweepModel AguaLArenaReinsertInvariant AguaLArenaReinsertHashPath AguaLArenaRehashRangesInvariant
  AguaLArenaGrowTail AguaLArenaSweepInvariant AguaLArenaSweepStepInvariant AguaLArenaSweepLoopInvariant.
Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowMarks AguaLArenaGrowUpModel AguaLArenaGrowthFrame
  AguaLArenaGrowthValues AguaLArenaGrowthGeometry AguaLArenaGrowthFinished AguaLArenaGrowSweepModel
  AguaLArenaReinsertInvariant AguaLArenaReinsertHashPath AguaLArenaRehashRangesInvariant AguaLArenaGrowTail
  AguaLArenaSweepInvariant AguaLArenaSweepStepInvariant AguaLArenaSweepLoopInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAfterClearInvariant.
Local Opaque U W add mul sub.
Theorem after_clear_slots kind a ob n oldn bt c KP hs m mf : RawLayout a ob n m ->
  U bt+U c+1<halfModulus -> U oldn<=U n -> 0<U n ->
  OldSlots a ob oldn bt c KP m -> GrowthHashOK kind c KP hs ->
  (forall j,U oldn<=U j -> U j<U n -> U (upRead m a ob j)<=U bt) ->
  (forall x,U x<U c -> exists j,U j<U oldn /\ upRead m a ob j=nodeWord bt x) ->
  afterClear kind a n oldn ob bt m=Some mf ->
  RawSlotsOK a ob n bt c KP hs mf /\ GrowthFrame a m mf /\
  readWord mf a (W 0)=readWord m a (W 0) /\ readWord mf a (W 1)=readWord m a (W 1).
Proof.
  intros Layout Bound Upper Positive Old Hash Free Nodes Run.
  pose proof (top_initial a ob n oldn bt c KP hs m Free Nodes) as Init.
  pose proof (sweep_invariant kind a ob n oldn bt c KP hs m m oldn
    (MarkRanges (W 0) (W 0) (W 0) (W 0)) Layout Bound Upper Positive Old Hash Init) as Sweep.
  unfold afterClear in Run.
  set (swept:=sweep kind a n oldn ob bt oldn (MarkRanges (W 0) (W 0) (W 0) (W 0)) m) in *.
  pose proof (top_finished_reinsertion a ob n oldn bt c KP hs m (fst swept) (snd swept) Sweep) as Reinsert.
  assert (A:U (rangeA1 (snd swept))<=U n) by
    (pose proof (top_first_bound a ob n oldn bt c KP hs m (fst swept) (W 0) (snd swept) Sweep); lia).
  assert (B:U (rangeB1 (snd swept))<=U n) by
    (pose proof (top_second_bound a ob n oldn bt c KP hs m (fst swept) (W 0) (snd swept) Sweep); lia).
  destruct (ranges_reinsertion_invariant kind a n oldn ob bt c KP hs (snd swept) m (fst swept) mf
    Layout A B Positive Bound Hash Reinsert Run) as [Final Slots].
  split; [exact Slots|]; split; [exact (reins_frame _ _ _ _ _ _ _ _ _ _ _ _ Final)|]; split.
  - exact (reins_header0 _ _ _ _ _ _ _ _ _ _ _ _ Final).
  - exact (reins_header1 _ _ _ _ _ _ _ _ _ _ _ _ Final).
Qed.
Print Assumptions after_clear_slots.
End AguaLArenaAfterClearInvariant.
