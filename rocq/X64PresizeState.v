(** Invariant shared by the three presize groups.  A spill changes one
    local word, and a successful header store advances the logical heap.
    In either case the caller's RET word and all 804 bytes survive. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CompilerBin X64Abi X64CheckerSetup X64CheckModeFrame
  X64CheckAPinBytes X64PinLoopExit X64PresizeBytes X64PresizeBodyBytes
  X64PresizeGroups X64PresizeReads X64PresizeMemory
  AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLPhysicalReturnAddress AguaLStackFrames
  AguaLAbiLayout AguaLAbiCall AguaLAbiRegionMemory AguaLConsPresize
  AguaCheckerTable AguaCheckerAbi.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64MemoryOwnership
  X64CompilerBin X64Abi X64CheckerSetup X64CheckModeFrame X64CheckAPinBytes
  X64PinLoopExit X64PresizeBytes X64PresizeBodyBytes X64PresizeGroups
  X64PresizeReads X64PresizeMemory AguaLTable AguaLTableFacts
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLPhysicalReturnAddress AguaLStackFrames
  AguaLAbiLayout AguaLAbiCall AguaLAbiRegionMemory AguaLConsPresize.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeState.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable fullPresizeBytes presizeOK presizeMem.

Definition OutsideWrites G q :=
  ~ InStack G (Z.to_nat (U q)) /\
  forall a len base, PresizeSlot G a len base ->
    ~ InArray G (pos64 (layoutTable G) (AguaL.tier0 a)) (Z.to_nat (U q)).

(** Keep the caller's live stack words too. The only local store is
    the zero index immediately below the saved return address. *)
Definition OutsideStores G origin q :=
  OutsideWrites G q \/
  ~ region (offset (sub (regs origin RSP) (W 40)) 32) 8 q /\
  forall a len base, PresizeSlot G a len base -> ~ region (headerBase G a) 8 q.

Record Ready b G m origin d : Prop := {
  pr_mem : MemRel G m (dmem d);
  pr_bounds : FrameBounds G d 5;
  pr_sp : regs d RSP = sub (regs origin RSP) (W 40);
  pr_ret : load 8 (dmem d) (regs origin RSP) = Some (U (afterPresizeCall b));
  pr_r15 : U (regs d R15) = Z.of_nat (tableAddress G);
  pr_r14 : regs d R14 = regs origin R14;
  pr_vec : zmms d = zmms origin;
  pr_image : TotalImage b (dmem d);
  pr_frame : forall q, OutsideStores G origin q -> dmem d q = dmem origin q
}.

Definition Apart b G :=
  forall i, (i < 804)%nat ->
    OutsideWrites G (presizeOffset b i).

Definition TotalPlacement b base size sp :=
  forall i, (i < 804)%nat -> CodeOutside base size sp (presizeOffset b i).

Lemma placed_outside d target base size ip pp sp input pins q :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size -> CodeOutside base size sp q ->
  OutsideWrites (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) q.
Proof.
  intros Call Size Place.
  assert (Small : (abiNeed checkerTable <= size)%nat).
  { rewrite <- checker_entry_size in Size. apply Nat2Z.inj_le in Size.
    unfold drvNeed in Size. lia. }
  pose proof (abi_call_geometry checkerTable base size ip pp sp input pins
    target d Call Small) as Geometry.
  assert (Outside : ~ (base <= Z.to_nat (U q) < base + size)%nat).
  { intro Inside. apply (Place (Z.to_nat (U q))).
    - left. exact Inside.
    - symmetry. apply address_coordinate. }
  split.
  - intro Stack. apply Outside.
    exact (@abi_stack_region checkerTable base size ip (List.length input)
      pp (List.length pins) _ checker_abi_table_valid Geometry Stack).
  - intros a len off Slot Cell. apply Outside.
    exact (presize_inside checkerTable base size ip (List.length input)
      pp (List.length pins) a len off _ checker_abi_table_valid Geometry Slot Cell).
Qed.

Lemma total_apart b d target base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size -> TotalPlacement b base size sp ->
  Apart b (abiLayout checkerTable base ip (List.length input) pp (List.length pins)).
Proof.
  intros Call Size Place i I.
  exact (placed_outside d target base size ip pp sp input pins _ Call Size (Place i I)).
Qed.

Lemma ready_unchanged b G m origin d t :
  Ready b G m origin d -> Unchanged d t -> Ready b G m origin t.
Proof.
  intros [M Bounds SP Ret Table Fuel Vec Image Frame] [Mem V P F T]. constructor.
  - now rewrite Mem.
  - unfold FrameBounds, frameTop. rewrite P. exact Bounds.
  - now rewrite P.
  - now rewrite Mem.
  - now rewrite T.
  - now rewrite F.
  - now rewrite V.
  - now rewrite Mem.
  - now rewrite Mem.
Qed.

Lemma ready_set_mem b G m origin d m' bytes :
  Ready b G m origin d -> MemRel G m' bytes ->
  load 8 bytes (regs origin RSP) = load 8 (dmem d) (regs origin RSP) ->
  TotalImage b bytes ->
  (forall q, OutsideStores G origin q -> bytes q = dmem d q) ->
  Ready b G m' origin (setMem d bytes).
Proof.
  intros [_ Bounds SP Ret Table Fuel Vec _ Frame] M Same Image Kept.
  constructor; [exact M|exact Bounds|exact SP|exact (eq_trans Same Ret)|
    exact Table|exact Fuel|exact Vec|exact Image|].
  intros q Away. exact (eq_trans (Kept q Away) (Frame q Away)).
Qed.

Lemma return_offset origin d :
  regs d RSP = sub (regs origin RSP) (W 40) ->
  regs origin RSP = offset (regs d RSP) 40.
Proof.
  intro SP. rewrite SP. symmetry.
  change (add (sub (regs origin RSP) (W 40)) (W 40) = regs origin RSP).
  apply sub_add_restore.
Qed.

Lemma image_index i x :
  nth_error (map B fullPresizeBytes) i = Some x -> (i < 804)%nat.
Proof.
  intro Cell.
  assert (I : (i < List.length (map B fullPresizeBytes))%nat).
  { apply nth_error_Some. rewrite Cell. discriminate. }
  now rewrite length_map, total_size in I.
Qed.

Lemma ready_spill b G m origin d :
  LayoutOk G -> Apart b G -> Ready b G m origin d ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 32) = Some old) /\
  Ready b G m origin
    (setMem d (store 8 (dmem d) (offset (regs d RSP) 32) (U (W 0)))).
Proof.
  intros L Away Start.
  pose proof (pr_bounds _ _ _ _ _ Start) as Bounds.
  pose proof (pr_mem _ _ _ _ _ Start) as M.
  assert (Region : StackAddresses G (region (offset (regs d RSP) 32) 8)).
  { intros q [k [K Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 5 (32+k) L Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 5 (32+k) Bounds ltac:(lia)). }
  split.
  - apply load_owned. intros k K.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) 32) k)).
    apply (mem_stack M). apply Region. exists k. split; [exact K|reflexivity].
  - apply (ready_set_mem b G m origin d _ _ Start).
    + change (MemRel G m (dmem
        (setMem d (store 8 (dmem d) (offset (regs d RSP) 32) (U (W 0)))))).
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) 32) 8).
      * exact L.
      * exact M.
      * exact Region.
      * apply frame_store.
      * apply store_ownership.
    + rewrite (return_offset origin d (pr_sp _ _ _ _ _ Start)).
      apply store_preserves_disjoint_word.
      apply (@array_words_disjoint (regs d RSP) 4 5).
      * unfold wordModulus. lia.
      * unfold wordModulus. lia.
      * lia.
    + intros i x Cell. rewrite store_word_frame.
      * exact (pr_image _ _ _ _ _ Start i x Cell).
      * intros k K Same. apply (proj1 (Away i (image_index i x Cell))).
        apply Region. exists k. split; assumption.
    + intros q Outside. rewrite store_word_frame; [reflexivity|].
      intros k K Same. destruct Outside as [[Off _]|[Off _]]; apply Off.
      * apply Region. exists k. split; assumption.
      * rewrite <- (pr_sp _ _ _ _ _ Start). exists k. split; assumption.
Qed.

Lemma ready_store b G m origin d a len base n :
  LayoutOk G -> Apart b G -> Ready b G m origin d ->
  PresizeSlot G a len base -> presizeOK m a n = true ->
  (exists old, load 8 (dmem d) (headerBase G a) = Some old) /\
  Ready b G (presizeMem m a n) origin (headerWrite G d a (evalBin BSub n (W 8))).
Proof.
  intros L Away Start Slot OK.
  pose proof (pr_mem _ _ _ _ _ Start) as M.
  destruct (presize_store G m d a len base n L M Slot OK) as [Owned Post].
  split; [exact Owned|]. unfold headerWrite.
  apply (ready_set_mem b G m origin d _ _ Start); [exact Post| | |].
  - pose proof (pr_bounds _ _ _ _ _ Start) as Bounds.
    assert (Top : regs origin RSP = address (frameTop d 5)).
    { rewrite (return_offset origin d (pr_sp _ _ _ _ _ Start)).
      rewrite <- (address_coordinate (regs d RSP)) at 1. rewrite address_offset.
      reflexivity. }
    rewrite Top. apply load_ext. intros k K.
    apply (presize_outside G m d a len base n _ L M Slot OK).
    rewrite address_offset, (@bounded_coordinate _ (@frame_return_bound G d 5 k L Bounds ltac:(lia))).
    intro Cell. apply (@layout_stack_array G L _ (@frame_return_stack G d 5 k Bounds K)).
    exists (pos64 (layoutTable G) (AguaL.tier0 a)). split.
    + exact (proj2 (@table_pos64_bounds _ _ (slot_dom _ _ _ _ Slot))).
    + exact Cell.
  - intros i x Cell.
    exact (eq_trans (presize_outside G m d a len base n (presizeOffset b i)
      L M Slot OK (proj2 (Away i (image_index i x Cell)) a len base Slot))
      (pr_image _ _ _ _ _ Start i x Cell)).
  - intros q [[_ Outside]|[_ Outside]].
    + exact (presize_outside G m d a len base n q L M Slot OK (Outside a len base Slot)).
    + exact (frame_memory (header_frame G d a (evalBin BSub n (W 8)))
        q (Outside a len base Slot)).
Qed.

End X64PresizeState.
Print Assumptions X64PresizeState.total_apart.
Print Assumptions X64PresizeState.ready_unchanged.
Print Assumptions X64PresizeState.ready_spill.
Print Assumptions X64PresizeState.ready_store.
