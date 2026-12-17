(** First reserved-name vector element. The machine and source bounds
    refer to the same tier-zero array after the string append. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinStart X64PresizeFrame X64PresizeReads
  X64InternEntryBytes X64InternEntrySteps X64RomNamesHead X64RomEqCaller
  X64NanonPushMemory X64NstrReads X64NstrPush X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf AguaLAbiBinaryValues
  AguaLArenaAppend AguaLCheckLoadedNames AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalSeparation AguaLPhysicalMemoryFrame
  AguaLPhysicalArrayRegions AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame
  AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinStart X64PresizeFrame X64PresizeReads
  X64InternEntryBytes X64InternEntrySteps X64RomNamesHead X64RomEqCaller
  X64NanonPushMemory X64NstrReads X64NstrPush X64CodeOverlay X64InternalImage X64AbiMemRelHidden
  AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf AguaLAbiBinaryValues
  AguaLArenaAppend AguaLCheckLoadedNames AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalSeparation AguaLPhysicalMemoryFrame
  AguaLPhysicalArrayRegions AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomVectorMemory.

Definition vectorLen m := AguaL.len64 m (AguaL.tier0 128).
Definition vectorHeap m := vectorStore m (W 1) [W 67108864; W 12].
Definition vectorWrite G d := heapWrite G d 128 1 (W 67108864).
Definition VectorRoom m :=
  1 < U (vectorLen m) /\
  (1 < List.length (AguaL.words m (AguaL.tier0 128)))%nat /\
  AguaL.bound (W 1) (AguaL.words m (AguaL.tier0 128)) = true.

Lemma vector_capacity :
  1 < U (W (abiSizeZ checkerTable (AguaL.tier0 128))) /\
  1 < abiSizeZ checkerTable (AguaL.tier0 128).
Proof. vm_compute. split; reflexivity. Qed.
Lemma vector_location : base64 checkerTable (AguaL.tier0 128) = 1120.
Proof. vm_compute. reflexivity. Qed.

Local Opaque load X64.store checkerTable nstrPushed.
Lemma vector_size input pins :
  Z.of_nat (List.length (AguaL.words (nstrPushed input pins) (AguaL.tier0 128))) =
    abiSizeZ checkerTable (AguaL.tier0 128).
Proof. rewrite nstr_append, append_size. apply advanced_size. Qed.

Lemma first_room input pins : VectorRoom (nstrPushed input pins).
Proof.
  unfold VectorRoom, vectorLen, AguaL.len64, AguaL.bound.
  split.
  - rewrite vector_size. exact (proj1 vector_capacity).
  - split.
    + apply Nat2Z.inj_lt. rewrite vector_size. exact (proj2 vector_capacity).
    + apply Z.ltb_lt. rewrite vector_size. exact (proj2 vector_capacity).
Qed.

Lemma vector_base G m d :
  layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  load 8 (dmem d) (addr d (slot R15 1120)) = Some (U (headerBase G 128)).
Proof.
  intros Table M Base. pose proof (proj1 reserved_location) as Dom.
  pose proof vector_location as Loc. rewrite <- Table in Dom, Loc.
  change (load 8 (dmem d) (descriptor d 1120) = Some (U (headerBase G 128))).
  rewrite (@descriptor_table_cell G d 1120 Base), <- Loc.
  exact (mem_base M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

Definition savedHandle d := pinWrite d 24 (W 67108864).
Definition savedBoth d := pinWrite (savedHandle d) 0 (W 12).
Definition OwnedAt d i := exists old,
  load 8 (dmem d) (offset (regs d RSP) (8*i)) = Some old.

Lemma vector_local b G m d i v :
  LayoutOk G -> LayoutApart (checkerImage b) G -> FrameBounds G d 5 ->
  MemRel G m (dmem d) -> LoadedImage (checkerImage b) (dmem d) -> (i < 5)%nat ->
  let t := pinWrite d (8*i) v in
  OwnedAt d i /\ MemRel G m (dmem t) /\ LoadedImage (checkerImage b) (dmem t).
Proof.
  intros Layout Apart Bounds M Loaded I t.
  assert (Region : StackAddresses G (region (offset (regs d RSP) (8*i)) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 5 (8*i+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 5 (8*i+j) Bounds ltac:(lia)). }
  split.
  - unfold OwnedAt. apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) (8*i)) j)).
    apply (mem_stack M). apply Region. exists j. split; [exact J|reflexivity].
  - split.
    + unfold t, pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) (8*i)) 8);
        [exact Layout|exact M|exact Region|apply frame_store|apply store_ownership].
    + intros q val Cell. unfold t. rewrite pin_write_outside; [exact (Loaded q val Cell)|].
      intro Hit. pose proof (Apart _ (or_intror (or_introl (Region q Hit)))) as Absent.
      rewrite address_coordinate, Cell in Absent. discriminate.
Qed.

Record SavedSlots b d : Prop := {
  sv_cursor : NameSlot d 0 (W 12);
  sv_count : NameSlot d 1 (W 51);
  sv_index : NameSlot d 2 (W 1);
  sv_handle : NameSlot d 3 (W 67108864);
  sv_return : NameSlot d 5 (afterRomNamesCall b)
}.

Lemma saved_slots b G d : ReturnedSlots b G d -> SavedSlots b (savedBoth d).
Proof.
  intros [Bounds Start Count Index Ret].
  assert (Through : forall j v, (j <= 5)%nat -> j <> 0%nat -> j <> 3%nat ->
    NameSlot d j v -> NameSlot (savedBoth d) j v).
  { intros j v J A B0 Read.
    exact (name_slot_other (savedHandle d) 0 j (W 12) v ltac:(lia) J ltac:(lia)
      (name_slot_other d 3 j (W 67108864) v ltac:(lia) J ltac:(lia) Read)). }
  constructor.
  - exact (name_slot_store (savedHandle d) 0 (W 12)).
  - exact (Through 1 _ ltac:(lia) ltac:(lia) ltac:(lia) Count).
  - exact (Through 2 _ ltac:(lia) ltac:(lia) ltac:(lia) Index).
  - exact (name_slot_other (savedHandle d) 0 3 (W 12) _ ltac:(lia) ltac:(lia) ltac:(lia)
      (name_slot_store d 3 (W 67108864))).
  - exact (Through 5 _ ltac:(lia) ltac:(lia) ltac:(lia) Ret).
Qed.

Lemma vector_write b G m d :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> MemRel G m (dmem d) -> LoadedImage (checkerImage b) (dmem d) ->
  VectorRoom m -> SavedSlots b d ->
  let t := vectorWrite G d in
  (exists old, load 8 (dmem d) (cell G 128 1) = Some old) /\
  MemRel G (vectorHeap m) (dmem t) /\ LoadedImage (checkerImage b) (dmem t) /\
  load 8 (dmem t) (cell G 128 1) = Some (U (W 67108864)) /\ SavedSlots b t.
Proof.
  intros Layout Table Apart Bounds M Loaded [_ [Fit _]] Slots t.
  pose proof (proj1 reserved_location) as Dom. rewrite <- Table in Dom.
  pose proof (cell_region G m d 128 1 Layout M Dom Fit) as Region.
  pose proof (proj2 (@table_pos64_bounds _ _ Dom)) as Index.
  split; [exact (cell_owned G m d 128 1 M Dom Fit)|].
  split; [exact (cell_memory G m d 128 1 (W 67108864) Layout M Dom Fit)|].
  split.
  - intros q val Cell. transitivity (dmem d q); [|exact (Loaded q val Cell)].
    apply (frame_memory (cell_frame G d 128 1 (W 67108864)) q).
    intro Hit.
    assert (A : InArrays G (Z.to_nat (U q))).
    { exists (pos64 (layoutTable G) (AguaL.tier0 128)). exact (conj Index (Region q Hit)). }
    pose proof (Apart _ (or_intror (or_intror A))) as Absent.
    rewrite address_coordinate, Cell in Absent. discriminate.
  - split; [exact (@load_store_word (dmem d) (cell G 128 1) (W 67108864))|].
    assert (Keep : forall i v, (i <= 5)%nat -> NameSlot d i v -> NameSlot t i v).
    { intros i v I Read.
      change (load 8 (dmem (heapWrite G d 128 1 (W 67108864)))
        (offset (regs d RSP) (8*i)) = Some (U v)).
      rewrite (@frame_load _ _ _ _ 8 (cell_frame G d 128 1 (W 67108864))); [exact Read|].
      intros j J. rewrite offset_add, <- (address_coordinate (regs d RSP)), address_offset.
      eapply array_addresses_stack_safe; [exact Layout|exact Index|exact Region|].
      unfold FrameBounds, frameTop in Bounds. unfold InStack. lia. }
    destruct Slots as [Cursor Count Pos Handle Ret]. constructor.
    + exact (Keep 0 _ ltac:(lia) Cursor).
    + exact (Keep 1 _ ltac:(lia) Count).
    + exact (Keep 2 _ ltac:(lia) Pos).
    + exact (Keep 3 _ ltac:(lia) Handle).
    + exact (Keep 5 _ ltac:(lia) Ret).
Qed.

End X64RomVectorMemory.
Print Assumptions X64RomVectorMemory.first_room X64RomVectorMemory.vector_write.
