(** Spill the actual returned handle into a caller slot. The caller has
    five local words and its own return word. Code and represented memory
    are disjoint from the spill, and the unsigned guard includes equality. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64Ownership X64CompilerBin X64CheckAPinStart X64PresizeFrame
  X64RomNamesHead X64RomBlockOps X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64Ownership X64CompilerBin X64CheckAPinStart X64PresizeFrame
  X64RomNamesHead X64RomBlockOps X64CodeOverlay X64AbiMemRelHidden X64InternalImage
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReservedSlots.
Local Opaque load X64.store.

Definition slotOwned d j := exists old, load 8 (dmem d) (offset (regs d RSP) (8*j)) = Some old.
Definition slotSaved d j := pinWrite d (8*j) (regs d RAX).
Definition capRegister d j := setReg (slotSaved d j) RAX (W 4294967296).
Definition capChecked d j := cmpAcc (capRegister d j) (regs d RAX).
Definition argReady d j (reload : bool) :=
  if reload then setReg (capChecked d j) RDI (regs d RAX) else capChecked d j.
Definition fuelChecked d j reload := burned (argReady d j reload).
Definition capFlags d := subFlags (W 4294967296) (regs d RAX) (sub (W 4294967296) (regs d RAX)).
Definition fuelFlags d := subFlags (regs d R14) (W 1) (sub (regs d R14) (W 1)).

Theorem spill_result b G h d j :
  (j < 5)%nat -> LayoutOk G -> FrameBounds G d 5 -> MemRel G h (dmem d) ->
  LayoutApart (checkerImage b) G -> LoadedImage (checkerImage b) (dmem d) ->
  slotOwned d j /\ MemRel G h (dmem (slotSaved d j)) /\
  LoadedImage (checkerImage b) (dmem (slotSaved d j)) /\
  Pres G (frameTop d 5) (dmem d) (dmem (slotSaved d j)).
Proof.
  intros J Layout Bounds M Apart Loaded.
  assert (Region : StackAddresses G (region (offset (regs d RSP) (8*j)) 8)).
  { intros q [i [I Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 5 (8*j+i) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 5 (8*j+i) Bounds ltac:(lia)). }
  split.
  - unfold slotOwned. apply load_owned. intros i I.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) (8*j)) i)).
    apply (mem_stack M). apply Region. exists i. split; [exact I|reflexivity].
  - split.
    + unfold slotSaved, pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) (8*j)) 8);
        [exact Layout|exact M|exact Region|apply frame_store|apply store_ownership].
    + split.
      * intros q val Cell. unfold slotSaved. rewrite pin_write_outside; [exact (Loaded q val Cell)|].
        intro Hit. pose proof (Apart _ (or_intror (or_introl (Region q Hit)))) as Absent.
        rewrite address_coordinate, Cell in Absent. discriminate.
      * unfold slotSaved, pinWrite.
        eapply pres_of_memory_frame with (d:=d)
          (u:=setMem d (store 8 (dmem d) (offset (regs d RSP) (8*j)) (U (regs d RAX))))
          (B:=region (offset (regs d RSP) (8*j)) 8).
        -- apply store_ownership.
        -- apply frame_store.
        -- intros q [i [I Eq]]. subst q. unfold WritableAddress, Writable. left.
           rewrite offset_add, (@frame_offset_coordinate G d 5 (8*j+i) Layout Bounds ltac:(lia)).
           unfold FrameBounds, frameTop in *. lia.
Qed.

Lemma saved_slot d j t k w :
  regs t RSP = regs d RSP -> dmem t = dmem (slotSaved d j) ->
  NameSlot (slotSaved d j) k w -> NameSlot t k w.
Proof.
  intros SP Same Read. unfold NameSlot. rewrite SP, Same. exact Read.
Qed.

Lemma current_slot d j : NameSlot (capChecked d j) j (regs d RAX).
Proof.
  exact (saved_slot d j (capChecked d j) j (regs d RAX) eq_refl eq_refl
    (name_slot_store d j (regs d RAX))).
Qed.

Lemma unsigned_be x y :
  test CBE (subFlags x y (sub x y)) = (U x <=? U y).
Proof.
  cbn [test]. rewrite sub_carry_unsigned, sub_zero_equal.
  destruct (U x <? U y) eqn:Less.
  - apply Z.ltb_lt in Less. rewrite (proj2 (Z.leb_le (U x) (U y)) ltac:(lia)). reflexivity.
  - apply Z.ltb_ge in Less. destruct (U x =? U y) eqn:Same.
    + apply Z.eqb_eq in Same. rewrite (proj2 (Z.leb_le (U x) (U y)) ltac:(lia)). reflexivity.
    + apply Z.eqb_neq in Same. rewrite (proj2 (Z.leb_gt (U x) (U y)) ltac:(lia)). reflexivity.
Qed.

Lemma guard_flag d j :
  test CBE (status (capChecked d j)) = (4294967296 <=? U (regs d RAX)).
Proof. exact (unsigned_be (W 4294967296) (regs d RAX)). Qed.

Lemma fuel_flag d j reload :
  test CB (status (fuelChecked d j reload)) = Z.eqb (U (regs d R14)) 0.
Proof.
  destruct reload.
  - exact (empty_carry (argReady d j true)).
  - exact (empty_carry (argReady d j false)).
Qed.

End X64ReservedSlots.
