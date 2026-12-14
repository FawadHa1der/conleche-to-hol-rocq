(** The setup writes leave every address outside the entire mapped
    region and caller return word unchanged. In particular the next
    instructions can be loaded once in the initial caller image. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Abi X64DeclineBytes
  X64DriverEntryBytes X64SetupTailBytes X64CheckerSetup X64SetupStoreBytes
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiStoreContents
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiRomMemory
  AguaLAbiGlobalCell AguaLAbiModeSetup AguaCheckerTable.
Import X64Words X64 X64Memory X64Abi X64DeclineBytes X64DriverEntryBytes
  X64SetupTailBytes X64CheckerSetup X64SetupStoreBytes AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall AguaLAbiStores AguaLAbiStoreStep
  AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiDescriptorValues
  AguaLAbiDescriptorMemory AguaLAbiRomMemory AguaLAbiGlobalCell AguaLAbiModeSetup.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckerEntryFrame.
Local Opaque abiNeed abiVals checkerTable Nat.pow.

Lemma enter_address b : 0 <= b -> b + 1763474 < wordModulus ->
  U (enterPC b) = b + 1763474.
Proof. intros. unfold enterPC. rewrite U_W. apply Z.mod_small. lia. Qed.

Definition OutsideCall base size sp q :=
  forall x, (base <= x < base + size \/ sp <= x < sp + 8)%nat -> q <> address x.

Theorem checker_entry_frame b d target base size ip pp sp input pins ready q :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  OutsideCall base size sp q -> dmem ready q = dmem d q.
Proof.
  intros Call Size Entered Outside.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  assert (Called : regs (called b d target) R8 = address base) by exact Base.
  assert (Scratch : scratch d = address (base + abiNeed checkerTable)).
  { unfold scratch. rewrite Base, <- checker_allocation. unfold add, address.
    rewrite !U_W, W_add_mod, Z.add_comm, W_add_mod, Z.add_comm, Nat2Z.inj_add.
    reflexivity. }
  assert (Cell : setupAddress (called b d target) (abiGlobalOffset checkerTable 8) =
      address (base + abiGlobalOffset checkerTable 8)).
  { exact (@setup_cell_natural _ _ _ Called). }
  pose proof checker_allocation as Amount.
  pose proof (abi_global_offset checkerTable 8) as Mode.
  rewrite checker_mode_offset in Mode. unfold driverNeed in Size. unfold allocation in Amount.
  rewrite (mode_setup_memory _ _ _ _ _ Entered).
  unfold initializedMemory. rewrite setup_memory_outside.
  - rewrite Cell. change (store 8 (callMemory b d target)
      (address (base + abiGlobalOffset checkerTable 8)) (U (W 3)) q=dmem d q).
    unfold callMemory,entryMemory,saveMemory,returnSlot.
    rewrite Scratch, (call_stack Call).
    rewrite store_word_frame by (intros j J; rewrite address_offset; apply Outside; left; lia).
    rewrite store_word_frame by (intros j J; rewrite address_offset; apply Outside; right; lia).
    rewrite store_word_frame by (intros j J; rewrite !address_offset; apply Outside; left; lia).
    apply store_word_frame. intros j J. rewrite address_offset. apply Outside; left; lia.
  - intros j J. rewrite checker_store_count in J.
    apply Nat2Z.inj_lt in J. rewrite Nat2Z.inj_mul in J.
    change (Z.of_nat j < 42888) in J.
    rewrite (@setup_cell_natural _ _ _ Called), address_offset. apply Outside; left; lia.
Qed.

End X64CheckerEntryFrame.
Print Assumptions X64CheckerEntryFrame.checker_entry_frame.
