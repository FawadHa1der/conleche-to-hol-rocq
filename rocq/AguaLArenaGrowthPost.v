(** The full slot-growth postcondition restores the existing physical layout
    and logical SlotsOK interface, keeping the original node/key interpretation. *)
From Stdlib Require Import ZArith.ZArith Lists.List micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowthValues AguaLArenaGrowthFinished AguaLArenaGrowthFrame AguaLArenaReinsertHashPath
  AguaLArenaGrowOriginalModel AguaLArenaClearGeometry AguaLArenaWholeGrowthSlots.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaGrowthValues
  AguaLArenaGrowthFinished AguaLArenaGrowthFrame AguaLArenaReinsertHashPath AguaLArenaGrowOriginalModel
  AguaLArenaClearGeometry AguaLArenaWholeGrowthSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthPost.
Local Opaque U W add mul sub.
Theorem growth_base sa m mf tier : sa<>1%nat -> GrowthFrame (tierA sa tier) m mf -> slotBase mf tier=slotBase m tier.
Proof.
  intros Separate Frame; unfold slotBase,readWord.
  rewrite (growth_words _ _ _ Frame (tier0 1)); [reflexivity|].
  intro Same; apply (f_equal arr) in Same; cbn [arr tier0 tierA] in Same; congruence.
Qed.
Theorem growth_post schema kind hash KP m tier c count mf : SchemaWF schema ->
  TierLayout schema m tier -> U c=Z.of_nat count -> U (slotBase m tier)+U c+1<halfModulus ->
  SlotsOK schema hash KP m tier count -> GrowthHashOK kind c (KP m tier) (hash m tier) ->
  growModel (slotArray schema) kind tier m=Some mf ->
  TierLayout schema mf tier /\
  SlotsOK schema (fun _ _=>hash m tier) (fun _ _=>KP m tier) mf tier count /\
  GrowthFrame (tierA (slotArray schema) tier) m mf /\
  slotCount (slotArray schema) mf tier=mul (slotCount (slotArray schema) m tier) (W 2) /\
  slotOffset (slotArray schema) mf tier=slotOffset (slotArray schema) m tier /\ slotBase mf tier=slotBase m tier.
Proof.
  intros WF Layout Count Bound Slots Hash Run.
  destruct (whole_growth_raw_slots schema kind hash KP m tier c count mf Layout Count Bound Slots Hash Run)
    as [Raw [Frame [NewCount [NewOffset Room]]]].
  pose proof (growth_base _ _ _ _ (slots_ctl_distinct schema WF) Frame) as Base.
  destruct (clear_numeric_room schema m tier Layout Room) as [Double Capacity].
  split.
  - unfold TierLayout; rewrite (growth_sizes _ _ _ Frame),NewCount,NewOffset,Double.
    destruct Layout as [Len [Positive [Multiple [OldRoom Persistent]]]].
    split; [exact Len|]; split; [lia|]; split.
    + rewrite Z.mul_mod,Multiple,Z.mul_0_r,Z.mod_0_l by lia; reflexivity.
    + split; [lia|exact Persistent].
  - split.
    + apply raw_slots_original with c; [exact Count|].
      unfold slotStart; rewrite NewOffset,NewCount,Base; exact Raw.
    + exact (conj Frame (conj NewCount (conj NewOffset Base))).
Qed.
Print Assumptions growth_post.
End AguaLArenaGrowthPost.
