(** The nested anonymous call finished. Reconstruct the fourteen-slot
    reader stack frame from the two original CALL states and re-read its
    cursor and return address from memory after the four array writes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinStart X64PresizeFrame X64RomNamesHead
  X64RomNameBytes X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonPersistentCall X64NanonPushFrame X64NanonPushReturn
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonPush AguaL AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinStart X64PresizeFrame X64RomNamesHead
  X64RomNameBytes X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonPersistentCall X64NanonPushFrame X64NanonPushReturn
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64RomNameDispatch X64RomChildBytes X64NanonEpilogueFrame X64NanonEpilogue.
Import X64RomNameDispatch X64RomChildBytes X64NanonEpilogueFrame X64NanonEpilogue.
Module X64RomChildFrame.
Local Opaque load checkerTable presized nanonPushed.


Definition Recursion b G input pins parent t :=
  AtTagCall b G (presized input pins) (W 1) (afterParentCall b) (B 0) (machine parent) t.

Lemma child_bounds b G input pins parent t s :
  FrameBounds G (machine parent) 0 ->
  Recursion b G input pins parent t ->
  AnonymousReturn b G input pins (machine t) s ->
  FrameBounds G (machine s) 14 /\
  U (regs (machine s) RSP) + 112 = U (regs (machine parent) RSP).
Proof.
  intros Bounds Call Anon.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Call) as Distance.
  pose proof (anon_unsigned _ _ _ _ _ _ Anon) as SP.
  pose proof (proj1 (tc_bounds _ _ _ _ _ _ _ _ Call)) as Lower.
  pose proof (U_range (regs (machine t) RSP)).
  unfold FrameBounds, frameTop in Bounds |- *. lia.
Qed.

Definition ChildOffStack b G :=
  forall i, ChildRange i -> ~ InStack G (Z.to_nat (U (romNameOffset b i))).

Definition spill d := pinWrite d 16 (W 0).

Lemma child_spill b G input pins parent t s :
  LayoutOk G -> layoutTable G = checkerTable -> ChildOffStack b G ->
  Recursion b G input pins parent t ->
  AnonymousReturn b G input pins (machine t) s ->
  FrameBounds G (machine s) 14 -> ChildImage b (dmem (machine s)) ->
  let d := machine s in
  (exists old, load 8 (dmem d) (offset (regs d RSP) 16) = Some old) /\
  MemRel G (nanonPushed input pins) (dmem (spill d)) /\
  ChildImage b (dmem (spill d)) /\
  NameSlot (spill d) 0 (W 1) /\
  NameSlot (spill d) 2 (W 0) /\
  NameSlot (spill d) 14 (afterParentCall b) /\
  (forall q, ~ InStack G (Z.to_nat (U q)) \/ U (regs (machine parent) RSP) <= U q ->
     dmem (spill d) q = dmem d q).
Proof.
  intros Layout Table Apart Call Anon Bounds Image d.
  pose proof (anon_mem _ _ _ _ _ _ Anon) as Memory.
  pose proof (anon_keep _ _ _ _ _ _ Anon) as Keep.
  pose proof (anon_sp _ _ _ _ _ _ Anon) as SP.
  pose proof (anon_unsigned _ _ _ _ _ _ Anon) as Unsigned.
  assert (Region : StackAddresses G (region (offset (regs d RSP) 16) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 14 (16+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 14 (16+j) Bounds ltac:(lia)). }
  assert (Same : forall q, ~ InStack G (Z.to_nat (U q)) \/ U (regs (machine parent) RSP) <= U q ->
     dmem (spill d) q = dmem d q).
  { intros q Safe. unfold spill. apply pin_write_outside. intro Hit.
    destruct Safe as [Off|Above]; [exact (Off (Region q Hit))|].
    destruct Hit as [j [J Eq]]. subst q. rewrite offset_add in Above.
    pose proof (tc_distance _ _ _ _ _ _ _ _ Call) as Dist.
    assert (Fits : U (offset (regs d RSP) (16+j)) = U (regs d RSP) + Z.of_nat (16+j)).
    { unfold offset. rewrite U_W. apply Z.mod_small.
      pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
      unfold FrameBounds, frameTop in Bounds. unfold d in *. lia. }
    rewrite Fits in Above. unfold d in Above. lia. }
  split.
  - apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) 16) j)).
    apply (mem_stack Memory). apply Region. exists j. split; [exact J|reflexivity].
  - split.
    + unfold spill, pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) 16) 8).
      * exact Layout.
      * exact Memory.
      * exact Region.
      * apply frame_store.
      * apply store_ownership.
    + split.
      * apply (child_image_frame b _ _ Image). intros i I. exact (Same _ (or_introl (Apart i I))).
      * split.
        -- apply (reader_slot_other d 2 0 (W 0) (W 1) ltac:(lia) ltac:(lia) ltac:(lia)).
           exact (restored_slot G (machine t) d 14 0 (W 1) Layout Table Bounds Keep SP
             ltac:(unfold d; lia) ltac:(lia) (tc_cursor _ _ _ _ _ _ _ _ Call)).
        -- split; [exact (name_slot_store d 2 (W 0))|]. split; [|exact Same].
           apply (reader_slot_other d 2 14 (W 0) (afterParentCall b) ltac:(lia) ltac:(lia) ltac:(lia)).
           exact (restored_slot G (machine t) d 14 14 (afterParentCall b) Layout Table Bounds Keep SP
             ltac:(unfold d; lia) ltac:(lia) (tc_caller_return _ _ _ _ _ _ _ _ Call)).
Qed.

End X64RomChildFrame.
