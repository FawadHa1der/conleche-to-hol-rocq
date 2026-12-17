(** Physical entry after the width guard and counter test. For the
    unary calls the argument is the handle just spilled and reloaded.
    The slot numbers below the pushed return word shift by one. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64RomNamesHead X64RomNamesDispatch X64RomPairFrame X64ReservedSlots
  X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLPhysicalCallPush.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64RomNamesHead X64RomNamesDispatch X64RomPairFrame X64ReservedSlots
  X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReservedEntry.
Local Opaque load X64.store.

Definition entered j reload dest ret d := State (callState (fuelChecked d j reload) ret) dest.
Record ReservedEntry b G h j reload dest ret d s : Prop := {
  re_state : s = entered j reload dest ret d;
  re_pc : pc s = dest;
  re_image : LoadedImage (checkerImage b) (dmem (machine s));
  re_memory : MemRel G h (dmem (machine s));
  re_bounds : FrameBounds G (machine s) 0;
  re_space : Distance G (machine s) = 1073741704;
  re_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  re_return : load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret);
  re_fits : U (regs d RAX) < 4294967296;
  re_arg : reload = true -> regs (machine s) RDI = regs d RAX;
  re_live : 0 < U (regs d R14);
  re_fuel : U (regs (machine s) R14) = U (regs d R14) - 1;
  re_flags : status (machine s) = fuelFlags d;
  re_no_carry : test CB (status (machine s)) = false;
  re_local : NameSlot (machine s) (Datatypes.S j) (regs d RAX);
  re_other : forall i w, (i <= 5)%nat -> i <> j -> NameSlot d i w ->
    NameSlot (machine s) (Datatypes.S i) w
}.

Local Lemma call_slots d j t ret :
  (j < 5)%nat -> regs t RSP = regs d RSP -> dmem t = dmem (slotSaved d j) ->
  NameSlot (callState t ret) (Datatypes.S j) (regs d RAX) /\
  (forall i w, (i <= 5)%nat -> i <> j -> NameSlot d i w ->
    NameSlot (callState t ret) (Datatypes.S i) w).
Proof.
  intros J SP Same. split.
  - refine (name_call_slot t ret j (regs d RAX) ltac:(lia) _).
    exact (saved_slot d j t j (regs d RAX) SP Same (name_slot_store d j (regs d RAX))).
  - intros i w I Diff Old. refine (name_call_slot t ret i w I _).
    exact (saved_slot d j t i w SP Same
      (name_slot_other d j i (regs d RAX) w J I ltac:(lia) Old)).
Qed.

Local Lemma call_distance G t ret :
  CallRoom G t -> Distance G t = 1073741712 -> Distance G (callState t ret) = 1073741704.
Proof.
  intros Room Dist. unfold Distance in Dist |- *.
  rewrite call_stack, (@call_sp_unsigned G t Room). lia.
Qed.

Local Lemma return_at s u ret : machine s = u ->
  load 8 (dmem u) (regs u RSP) = Some (U ret) ->
  load 8 (dmem (machine s)) (regs (machine s) RSP) = Some (U ret).
Proof. intros At Word. rewrite At. exact Word. Qed.

Local Lemma from_registers b G h j reload dest ret d t s :
  (j < 5)%nat -> LayoutOk G -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> U (regs d RAX) < 4294967296 ->
  0 < U (regs d R14) ->
  MemRel G h (dmem (slotSaved d j)) -> LoadedImage (checkerImage b) (dmem (slotSaved d j)) ->
  s = entered j reload dest ret d -> pc s = dest -> machine s = callState t ret ->
  regs t RSP = regs d RSP -> dmem t = dmem (slotSaved d j) ->
  regs t R15 = regs d R15 -> (reload = true -> regs t RDI = regs d RAX) ->
  U (regs t R14) = U (regs d R14) - 1 ->
  status t = fuelFlags d -> test CB (status t) = false ->
  ReservedEntry b G h j reload dest ret d s.
Proof.
  intros J Layout Apart Bounds Room Space Table Fits Pos Memory Image
    StateEq PC Result SP Same Base Arg Burn Flags Carry.
  assert (StackT : FrameBounds G t 5).
  { unfold FrameBounds, frameTop. rewrite SP. exact Bounds. }
  assert (RoomT : CallRoom G t).
  { unfold CallRoom. rewrite SP. exact Room. }
  assert (SpaceT : Distance G t = 1073741712).
  { unfold Distance. rewrite SP. exact Space. }
  assert (Kept : forall r, r <> RSP -> regs (machine s) r = regs t r).
  { intros r Other. rewrite Result. exact (@call_register t ret r Other). }
  assert (Status : status (machine s) = status t) by (rewrite Result; reflexivity).
  rewrite <- Same in Memory, Image.
  destruct (@physical_call_push G h t 5 ret Layout Memory StackT RoomT) as [Mem Stack].
  pose proof (push_image b G t ret StackT RoomT Apart Image) as Loaded.
  pose proof (call_distance G t ret RoomT SpaceT) as Dist.
  pose proof (return_at s (callState t ret) ret Result (@call_return_word t ret)) as Ret.
  destruct (call_slots d j t ret J SP Same) as [Slot OtherSlots].
  rewrite <- Result in Mem, Stack, Loaded, Dist, Slot, OtherSlots.
  constructor.
  - exact StateEq.
  - exact PC.
  - exact Loaded.
  - exact Mem.
  - exact Stack.
  - exact Dist.
  - rewrite (Kept R15 ltac:(discriminate)), Base. exact Table.
  - exact Ret.
  - exact Fits.
  - rewrite (Kept RDI ltac:(discriminate)). exact Arg.
  - exact Pos.
  - rewrite (Kept R14 ltac:(discriminate)). exact Burn.
  - exact (eq_trans Status Flags).
  - rewrite Status. exact Carry.
  - exact Slot.
  - exact OtherSlots.
Qed.

Theorem reserved_entry b G h j reload dest ret d :
  (j < 5)%nat -> LayoutOk G -> LayoutApart (checkerImage b) G ->
  FrameBounds G d 5 -> CallRoom G d -> Distance G d = 1073741712 ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> U (regs d RAX) < 4294967296 ->
  0 < U (regs d R14) ->
  MemRel G h (dmem (slotSaved d j)) -> LoadedImage (checkerImage b) (dmem (slotSaved d j)) ->
  ReservedEntry b G h j reload dest ret d (entered j reload dest ret d).
Proof.
  intros J Layout Apart Bounds Room Space Table Fits Pos Memory Image.
  assert (Carry : test CB (status (fuelChecked d j reload)) = false).
  { rewrite fuel_flag. apply Z.eqb_neq. lia. }
  refine (from_registers b G h j reload dest ret d (fuelChecked d j reload)
    (entered j reload dest ret d) J Layout Apart Bounds Room Space Table Fits Pos Memory Image
    eq_refl eq_refl eq_refl _ _ _ _ _ _ Carry).
  - destruct reload; reflexivity.
  - destruct reload; reflexivity.
  - destruct reload; reflexivity.
  - intro Used. subst reload. reflexivity.
  - destruct reload.
    + exact (burned_positive_value (argReady d j true) Pos).
    + exact (burned_positive_value (argReady d j false) Pos).
  - destruct reload; reflexivity.
Qed.

End X64ReservedEntry.
