(** The original top-down sweep invariant, separating untouched lower slots,
    handled upper slots, marked entries, and nonwrapping live lookup paths. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaGrowthFrame
  AguaLArenaGrowthValues AguaLArenaGrowMarks AguaLArenaGrowUpModel AguaLArenaGrowSweepModel
  AguaLArenaReinsertInvariant AguaLArenaRehashRangesInvariant.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaGrowthFrame AguaLArenaGrowthValues
  AguaLArenaGrowMarks AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaReinsertInvariant AguaLArenaRehashRangesInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSweepInvariant.
Definition FoundT a ob n bt hs cursor m x := U cursor<=U (home (hs x) n) /\ exists d,
  U (home (hs x) n)+Z.of_nat d<U n /\ upRead m a ob (walk n (home (hs x) n) d)=nodeWord bt x /\
  forall e,(e<d)%nat -> LiveU bt (upRead m a ob (walk n (home (hs x) n) e)).
Record TopInv a ob n oldn bt c KP hs m0 m cursor ranges : Prop := {
  top_frame : GrowthFrame a m0 m;
  top_header0 : readWord m a (W 0)=readWord m0 a (W 0);
  top_header1 : readWord m a (W 1)=readWord m0 a (W 1);
  top_below : forall j,U j<U cursor -> upRead m a ob j=upRead m0 a ob j /\ sweepKey a ob j m=sweepKey a ob j m0;
  top_above : forall j,U cursor<=U j -> U j<U n ->
    RawSlotOK a ob (rangeA1 ranges) bt c KP (InSecond ranges) m (rangeA0 ranges) j;
  top_nodes : forall x,U x<U c ->
    (exists j,U j<U cursor /\ upRead m a ob j=nodeWord bt x) \/
    (exists j,U j<U n /\ upRead m a ob j=add (nodeWord bt x) markWord) \/ FoundT a ob n bt hs cursor m x;
  top_cursor_bound : U cursor<=U oldn;
  top_first_end : rangeA1 ranges=W 0 \/ U cursor<U (rangeA1 ranges);
  top_first_bound : U (rangeA1 ranges)<=U oldn;
  top_second_end : rangeB1 ranges=W 0 \/ U cursor<U (rangeB1 ranges);
  top_second_bound : U (rangeB1 ranges)<=U oldn
}.
Theorem top_initial a ob n oldn bt c KP hs m :
  (forall j,U oldn<=U j -> U j<U n -> U (upRead m a ob j)<=U bt) ->
  (forall x,U x<U c -> exists j,U j<U oldn /\ upRead m a ob j=nodeWord bt x) ->
  TopInv a ob n oldn bt c KP hs m m oldn (MarkRanges (W 0) (W 0) (W 0) (W 0)).
Proof.
  intros Free Nodes; constructor.
  - apply growth_frame_refl.
  - reflexivity.
  - reflexivity.
  - intros; split; reflexivity.
  - intros j Above Inside; left; apply Free; assumption.
  - intros x X; left; apply Nodes; exact X.
  - reflexivity.
  - left; reflexivity.
  - apply (proj1 (U_range oldn)).
  - left; reflexivity.
  - apply (proj1 (U_range oldn)).
Qed.
Theorem top_finished_reinsertion a ob n oldn bt c KP hs m0 m ranges :
  TopInv a ob n oldn bt c KP hs m0 m (W 0) ranges ->
  ReinsInv a ob n (rangeA1 ranges) bt c KP hs (InSecond ranges) m0 m (rangeA0 ranges).
Proof.
  intros [Frame H0 H1 Below Above Nodes Cursor AEnd ABound BEnd BBound]; constructor; try assumption.
  - intros j J; apply Above; [rewrite zero_unsigned; exact (proj1 (U_range j))|exact J].
  - intros x X; destruct (Nodes x X) as [[j [Before Value]]|[Marked|[Home [d [Bound [At Path]]]]]].
    + rewrite zero_unsigned in Before; pose proof (U_range j); lia.
    + left; exact Marked.
    + right; exists d; exact (conj At Path).
Qed.
Print Assumptions top_finished_reinsertion.
End AguaLArenaSweepInvariant.
