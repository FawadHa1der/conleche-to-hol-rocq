(** The callee's own return slot does not justify writing the caller's
    locals after a RET. Use the concrete ABI stack extent together with
    the measured post-return stack distance. The local write and later
    CALL preserve the represented heap and the full instruction image. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64FullFrame X64Ownership X64MemoryOwnership X64CallHoare X64CompilerBin
  X64CheckAPinStart X64PresizeFrame X64CheckerCallBytes X64InternEntryBytes
  X64RomNamesHead X64RomNamesDispatch X64RomVectorBytes X64RomPairBytes
  X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame
  AguaLStackFrames AguaLStackOwnership AguaLPhysicalCallPush AguaLAbiLayout.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64FullFrame X64Ownership X64MemoryOwnership X64CallHoare X64CompilerBin
  X64CheckAPinStart X64PresizeFrame X64CheckerCallBytes X64InternEntryBytes
  X64RomNamesHead X64RomNamesDispatch X64RomVectorBytes X64RomPairBytes
  X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame
  AguaLStackFrames AguaLStackOwnership AguaLPhysicalCallPush AguaLAbiLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPairFrame.
Local Opaque load X64.store abiSlot abiStack.

Definition StackSize G := Z.of_nat (stackHigh G) = Z.of_nat (stackLow G) + 1073741824.
Lemma abi_stack_size t base ip ni pp np : StackSize (abiLayout t base ip ni pp np).
Proof.
  unfold StackSize. cbn [abiLayout stackHigh stackLow].
  rewrite (Nat2Z.inj_add (base + abiSlot) abiStack), abi_stack_value. reflexivity.
Qed.

Definition Distance G d := U (regs d RSP) - Z.of_nat (stackLow G).
Lemma post_bounds G d :
  StackSize G -> Distance G d = 1073741712 -> FrameBounds G d 5 /\ CallRoom G d.
Proof.
  unfold StackSize, Distance, FrameBounds, frameTop, CallRoom.
  pose proof (U_range (regs d RSP)). lia.
Qed.

Definition saved d := pinWrite d 0 (regs d RAX).
Definition cursorArg d := setReg (saved d) RDI (regs d RAX).
Definition countArg d := setReg (cursorArg d) R8 (W 16).
Definition pairArgs d := setReg (countArg d) R9 (W 55).
Definition pairBurn d := burned (pairArgs d).
Definition pairEntered b d := State (callState (pairBurn d) (afterPair b)) (romNamesPC b).
Definition pairExhausted b d := State (pairBurn d) (exhaustedPC b).
Definition CursorSlotOwned d := exists old, load 8 (dmem d) (offset (regs d RSP) 0) = Some old.

Lemma spill_cursor b G h d :
  LayoutOk G -> FrameBounds G d 5 -> MemRel G h (dmem d) ->
  LayoutApart (checkerImage b) G -> LoadedImage (checkerImage b) (dmem d) ->
  CursorSlotOwned d /\ MemRel G h (dmem (saved d)) /\
  LoadedImage (checkerImage b) (dmem (saved d)).
Proof.
  intros Layout Bounds Mem Apart Image.
  assert (Region : StackAddresses G (region (offset (regs d RSP) 0) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 5 (0+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 5 (0+j) Bounds ltac:(lia)). }
  split.
  - unfold CursorSlotOwned. apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) 0) j)).
    apply (mem_stack Mem). apply Region. exists j. split; [exact J|reflexivity].
  - split.
    + unfold saved, pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) 0) 8);
        [exact Layout|exact Mem|exact Region|apply frame_store|apply store_ownership].
    + intros q val Cell. unfold saved. rewrite pin_write_outside; [exact (Image q val Cell)|].
      intro Hit. pose proof (Apart _ (or_intror (or_introl (Region q Hit)))) as Absent.
      rewrite address_coordinate, Cell in Absent. discriminate.
Qed.

Lemma push_image b G d ret :
  FrameBounds G d 5 -> CallRoom G d -> LayoutApart (checkerImage b) G ->
  LoadedImage (checkerImage b) (dmem d) ->
  LoadedImage (checkerImage b) (dmem (callState d ret)).
Proof.
  intros Bounds Room Apart Image q val Cell.
  rewrite (full_memory (call_effects d ret)); [exact (Image q val Cell)|].
  intro Hit. pose proof (@call_region_stack G d 5 Bounds Room q Hit) as Inside.
  pose proof (Apart _ (or_intror (or_introl Inside))) as Absent.
  rewrite address_coordinate, Cell in Absent. discriminate.
Qed.

Record SecondEntry b G h d s : Prop := {
  entry_state : s = pairEntered b d;
  entry_image : LoadedImage (checkerImage b) (dmem (machine s));
  entry_names : RomNamesEntry b G h (regs d RAX) (W 16) (W 55) (afterPair b) s;
  entry_space : Distance G (machine s) = 1073741704;
  entry_live : 0 < U (regs d R14);
  entry_burn : U (regs (machine s) R14) = U (regs d R14) - 1;
  entry_local : NameSlot (machine s) 1 (regs d RAX);
  entry_above : forall j w, (1 <= j <= 5)%nat -> NameSlot d j w ->
    NameSlot (machine s) (Datatypes.S j) w
}.

Theorem second_entry b G h d :
  LayoutOk G -> LayoutApart (checkerImage b) G -> 0 <= b -> 2633170 + b < wordModulus ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem (saved d)) -> LoadedImage (checkerImage b) (dmem (saved d)) ->
  SecondEntry b G h d (pairEntered b d).
Proof.
  intros Layout Apart Low High Bounds Room Space Table Pos Memory Image.
  pose (t := pairBurn d).
  destruct (@physical_call_push G h t 5 (afterPair b) Layout Memory Bounds Room)
    as [Mem Stack].
  pose proof (push_image b G t (afterPair b) Bounds Room Apart Image) as Loaded.
  assert (Dist : Distance G (callState t (afterPair b)) = 1073741704).
  { unfold Distance in Space |- *. rewrite call_stack.
    change (U (callSP d) - Z.of_nat (stackLow G) = 1073741704).
    rewrite (@call_sp_unsigned G d Room). lia. }
  constructor.
  - reflexivity.
  - exact Loaded.
  - constructor; cbn [pairEntered machine pc].
    + reflexivity.
    + exact Mem.
    + exact Stack.
    + unfold Distance in Dist. change (Z.of_nat (stackLow G) + 48 <=
        U (regs (callState t (afterPair b)) RSP)). lia.
    + exact Table.
    + apply call_return_word.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact (original_image b _ (vector_image b _ Low High Loaded)).
  - exact Dist.
  - exact Pos.
  - change (U (regs (callState t (afterPair b)) R14) = U (regs d R14) - 1).
    rewrite call_register by discriminate. exact (burned_positive_value (pairArgs d) Pos).
  - exact (name_call_slot t (afterPair b) 0 (regs d RAX) ltac:(lia)
      (name_slot_store d 0 (regs d RAX))).
  - intros j w J Old. exact (name_call_slot t (afterPair b) j w ltac:(lia)
      (name_slot_other d 0 j (regs d RAX) w ltac:(lia) ltac:(lia) ltac:(lia) Old)).
Qed.

End X64RomPairFrame.
Print Assumptions X64RomPairFrame.abi_stack_size X64RomPairFrame.post_bounds
  X64RomPairFrame.spill_cursor X64RomPairFrame.second_entry.
