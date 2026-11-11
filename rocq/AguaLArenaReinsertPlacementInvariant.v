(** One actual kplaceW placement preserves the complete reinsertion
    invariant, deriving its source node and every memory-frame obligation. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaGrowthFrame
  AguaLArenaGrowthValues AguaLArenaGrowthNodeValues AguaLArenaGrowthGeometry AguaLArenaGrowUpModel
  AguaLArenaGrowSweepModel AguaLArenaReinsertInvariant AguaLArenaReinsertPlaceModel
  AguaLArenaReinsertMemoryFrame AguaLArenaReinsertPreservesLive AguaLArenaReinsertSlotInvariant AguaLArenaReinsertNodeInvariant.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaGrowthFrame AguaLArenaGrowthValues
  AguaLArenaGrowthNodeValues AguaLArenaGrowthGeometry AguaLArenaGrowUpModel AguaLArenaGrowSweepModel
  AguaLArenaReinsertInvariant AguaLArenaReinsertPlaceModel AguaLArenaReinsertMemoryFrame
  AguaLArenaReinsertPreservesLive AguaLArenaReinsertSlotInvariant AguaLArenaReinsertNodeInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertPlacementInvariant.
Definition markedIndex bt value := sub (sub (sub value markWord) bt) (W 1).
Local Opaque U W add mul sub.
Theorem reinsert_placement_invariant a ob n upper bt c KP hs later m0 m i j distance :
  RawLayout a ob n m0 -> U upper<=U n -> U i<U upper -> U j<U n -> 0<U n ->
  U bt+U c+1<halfModulus -> ReinsInv a ob n upper bt c KP hs later m0 m i ->
  halfModulus<=U (upRead m a ob i) -> (j=i \/ ~LiveU bt (upRead m a ob j)) ->
  j=walk n (home (hs (markedIndex bt (upRead m a ob i))) n) distance ->
  (forall e,(e<distance)%nat -> LiveU bt (upRead m a ob
    (walk n (home (hs (markedIndex bt (upRead m a ob i))) n) e))) ->
  ReinsInv a ob n upper bt c KP hs later m0
    (fst (reinsertPlacement a ob i j (sub (upRead m a ob i) markWord) (sweepKey a ob i m) m)) i.
Proof.
  intros Layout Upper Range J Positive Bound Inv Marked Stop At Path.
  pose proof (reins_frame a ob n upper bt c KP hs later m0 m i Inv) as Frame.
  pose proof (raw_layout_frame a ob n m0 m Frame Layout) as Current.
  assert (I:U i<U n) by lia.
  assert (Base:U bt<halfModulus) by (pose proof (U_range c); lia).
  pose proof (reins_slots a ob n upper bt c KP hs later m0 m i Inv) as Slots.
  destruct (reins_marked_slot a ob upper bt c KP later m i i Base (Slots i I) Marked)
    as [Live [Count [Key Location]]].
  set (v:=sub (upRead m a ob i) markWord) in *.
  set (x:=sub (sub v bt) (W 1)) in *.
  destruct (live_node_index bt c v Bound Live Count) as [X Node]; fold x in X,Node.
  assert (Value:LiveU bt v) by (unfold LiveU; split; [exact Live|lia]).
  assert (Source:upRead m a ob i=add (nodeWord bt x) markWord).
  { rewrite Node; symmetry; apply unmark_restore; exact Marked. }
  change (j=walk n (home (hs x) n) distance) in At.
  change (forall e,(e<distance)%nat -> LiveU bt (upRead m a ob (walk n (home (hs x) n) e))) in Path.
  constructor.
  - eapply growth_frame_trans; [exact Frame|apply reinsert_place_frame].
  - rewrite reinsert_headers with (n:=n) by (assumption || (rewrite zero_unsigned; lia)).
    exact (reins_header0 a ob n upper bt c KP hs later m0 m i Inv).
  - rewrite reinsert_headers with (n:=n) by (assumption || (rewrite one_unsigned; lia)).
    exact (reins_header1 a ob n upper bt c KP hs later m0 m i Inv).
  - apply reinsert_slots_preserved; try assumption; reflexivity.
  - rewrite <-Node.
    apply reinsert_nodes_preserved with (distance:=distance); try assumption.
    exact (reins_nodes a ob n upper bt c KP hs later m0 m i Inv).
Qed.
Print Assumptions reinsert_placement_invariant.
End AguaLArenaReinsertPlacementInvariant.
