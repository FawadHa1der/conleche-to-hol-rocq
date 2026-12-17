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


(** Transport the saved word before specializing the execution state.
    Neither the bytewise load nor the stack store needs to compute. *)
Lemma pair_slot d t j w :
  regs t RSP = regs d RSP -> dmem t = dmem (saved d) ->
  NameSlot (saved d) j w -> NameSlot t j w.
Proof.
  intros SP Mem Read.
  assert (SavedSP : regs (saved d) RSP = regs d RSP) by reflexivity.
  unfold NameSlot. rewrite SP, Mem, <- SavedSP.
  exact Read.
Qed.

Local Lemma pair_above d t ret :
  regs t RSP = regs d RSP -> dmem t = dmem (saved d) ->
  forall j w, (1 <= j <= 5)%nat -> NameSlot d j w ->
    NameSlot (callState t ret) (Datatypes.S j) w.
Proof.
  intros SP Mem j w J Old.
  refine (name_call_slot t ret j w ltac:(lia) _).
  exact (pair_slot d t j w SP Mem
    (name_slot_other d 0 j (regs d RAX) w ltac:(lia) ltac:(lia) ltac:(lia) Old)).
Qed.

Local Lemma pair_local d t ret :
  regs t RSP = regs d RSP -> dmem t = dmem (saved d) ->
  NameSlot (callState t ret) 1 (regs d RAX).
Proof.
  intros SP Mem. refine (name_call_slot t ret 0 (regs d RAX) ltac:(lia) _).
  exact (pair_slot d t 0 (regs d RAX) SP Mem (name_slot_store d 0 (regs d RAX))).
Qed.

Local Lemma call_distance G t ret : CallRoom G t -> Distance G t = 1073741712 ->
  Distance G (callState t ret) = 1073741704.
Proof.
  intros Room Space. unfold Distance in Space |- *.
  rewrite call_stack, (@call_sp_unsigned G t Room). lia.
Qed.

(** Keep the state and return-word fact symbolic while building both
    records. A rewrite on data transports a load without evaluating it. *)
Local Lemma return_at s u ret : machine s = u ->
  load 8 (dmem u) (regs u RSP) = Some (U ret) ->
  load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret).
Proof. intros At Word. rewrite At. exact Word. Qed.

Local Lemma call_names b G h arg s :
  0 <= b -> 2633170 + b < wordModulus ->
  pc s = romNamesPC b ->
  MemRel G h (dmem (machine s)) -> FrameBounds G (machine s) 0 ->
  LoadedImage (checkerImage b) (dmem (machine s)) ->
  Distance G (machine s) = 1073741704 ->
  U (regs (machine s) R15) = Z.of_nat (tableAddress G) ->
  load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U (afterPair b)) ->
  regs (machine s) RDI = arg -> regs (machine s) R8 = W 16 -> regs (machine s) R9 = W 55 ->
  RomNamesEntry b G h arg (W 16) (W 55) (afterPair b) s.
Proof.
  intros Low High PC Mem Stack Loaded Dist Table Ret Arg Count Base.
  constructor.
  - exact PC.
  - exact Mem.
  - exact Stack.
  - unfold Distance in Dist. lia.
  - exact Table.
  - exact Ret.
  - exact Arg.
  - exact Count.
  - exact Base.
  - exact (original_image b _ (vector_image b _ Low High Loaded)).
Qed.

Local Lemma second_from_registers b G h d t s :
  LayoutOk G -> LayoutApart (checkerImage b) G -> 0 <= b -> 2633170 + b < wordModulus ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem (saved d)) -> LoadedImage (checkerImage b) (dmem (saved d)) ->
  s = pairEntered b d -> pc s = romNamesPC b -> machine s = callState t (afterPair b) ->
  regs t RSP = regs d RSP -> dmem t = dmem (saved d) ->
  regs t R15 = regs d R15 ->
  regs t RDI = regs d RAX -> regs t R8 = W 16 -> regs t R9 = W 55 ->
  U (regs t R14) = U (regs d R14) - 1 ->
  SecondEntry b G h d s.
Proof.
  intros Layout Apart Low High Bounds Room Space Table Pos Memory Image
    StateEq PC Result SP Same Base Arg Count Index Burn.
  assert (StackT : FrameBounds G t 5).
  { unfold FrameBounds, frameTop. rewrite SP. exact Bounds. }
  assert (RoomT : CallRoom G t).
  { unfold CallRoom. rewrite SP. exact Room. }
  assert (SpaceT : Distance G t = 1073741712).
  { unfold Distance. rewrite SP. exact Space. }
  assert (Kept : forall r, r <> RSP -> regs (machine s) r = regs t r).
  { intros r Other. rewrite Result. exact (@call_register t (afterPair b) r Other). }
  rewrite <- Same in Memory, Image.
  destruct (@physical_call_push G h t 5 (afterPair b) Layout Memory StackT RoomT)
    as [Mem Stack].
  pose proof (push_image b G t (afterPair b) StackT RoomT Apart Image) as Loaded.
  pose proof (call_distance G t (afterPair b) RoomT SpaceT) as Dist.
  pose proof (return_at s (callState t (afterPair b)) (afterPair b) Result
    (@call_return_word t (afterPair b))) as Ret.
  pose proof (pair_local d t (afterPair b) SP Same) as Slot.
  pose proof (pair_above d t (afterPair b) SP Same) as Above.
  rewrite <- Result in Mem, Stack, Loaded, Dist, Slot, Above.
  constructor.
  - exact StateEq.
  - exact Loaded.
  - refine (call_names b G h (regs d RAX) s Low High PC Mem Stack Loaded Dist _ Ret _ _ _).
    + rewrite (Kept R15 ltac:(discriminate)), Base. exact Table.
    + rewrite (Kept RDI ltac:(discriminate)). exact Arg.
    + rewrite (Kept R8 ltac:(discriminate)). exact Count.
    + rewrite (Kept R9 ltac:(discriminate)). exact Index.
  - exact Dist.
  - exact Pos.
  - rewrite (Kept R14 ltac:(discriminate)). exact Burn.
  - exact Slot.
  - exact Above.
Qed.

Theorem second_entry b G h d :
  LayoutOk G -> LayoutApart (checkerImage b) G -> 0 <= b -> 2633170 + b < wordModulus ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> 0 < U (regs d R14) ->
  MemRel G h (dmem (saved d)) -> LoadedImage (checkerImage b) (dmem (saved d)) ->
  SecondEntry b G h d (pairEntered b d).
Proof.
  intros Layout Apart Low High Bounds Room Space Table Pos Memory Image.
  exact (second_from_registers b G h d (pairBurn d) (pairEntered b d)
    Layout Apart Low High Bounds Room Space Table Pos Memory Image
    eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    (burned_positive_value (pairArgs d) Pos)).
Qed.

End X64RomPairFrame.
