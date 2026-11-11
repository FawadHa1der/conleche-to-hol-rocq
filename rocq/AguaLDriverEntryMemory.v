(** The initial saves modify only the driver's extra sixteen bytes.
    The compiler allocation remains zero and all external buffers retain
    their bytes, as required for the first real CALL. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMask AguaLAbiLayout AguaLAbiMemoryFrame
  AguaLAbiDriverMask AguaLDriverEntry AguaLDriverEntryState.
Import X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMask AguaLAbiLayout AguaLAbiMemoryFrame
  AguaLAbiDriverMask AguaLDriverEntry AguaLDriverEntryState.
Unset Implicit Arguments.
Module AguaLDriverEntryMemory.
Local Opaque Nat.pow abiSlot abiNeed.
Theorem driver_entry_memory_frame t d base target : regs d R8=address base ->
  MemoryOn (fun q=>~DriverSavedMask t base q) (dmem d)
    (dmem (driverEntryReady d (address (abiNeed t)) target)).
Proof.
  intro Base; rewrite (@driver_ready_memory d base (abiNeed t) target Base); constructor.
  - eapply ownership_trans; apply store_ownership.
  - intros q Outside; rewrite store_word_frame.
    + apply store_word_frame; intros j J Same; apply Outside; exists j; split; [lia|exact Same].
    + intros j J Same; apply Outside; exists (8+j)%nat; split; [lia|].
      rewrite Same,!address_offset; f_equal; lia.
Qed.
Theorem driver_entry_outside t d base size target x : regs d R8=address base ->
  (drvNeed t<=size)%nat -> (Z.of_nat (base+size)<wordModulus)%Z -> (Z.of_nat x<wordModulus)%Z ->
  (x<base \/ base+size<=x)%nat ->
  dmem (driverEntryReady d (address (abiNeed t)) target) (address x)=dmem d (address x).
Proof.
  intros Base Need Fit X Away; apply (mask_same (driver_entry_memory_frame t d base target Base)).
  intro Mask; pose proof (driver_mask_coordinate t base size (address x) Need Fit Mask) as Bounds.
  rewrite address_value,Nat2Z.id in Bounds by exact X; unfold drvNeed in *; lia.
Qed.
Theorem driver_entry_zero t d base size target : regs d R8=address base ->
  (drvNeed t<=size)%nat -> (Z.of_nat (base+size)<wordModulus)%Z -> ZeroRegion (dmem d) base size ->
  ZeroRegion (dmem (driverEntryReady d (address (abiNeed t)) target)) base (abiNeed t).
Proof.
  intros Base Need Fit Zero x X.
  rewrite (mask_same (driver_entry_memory_frame t d base target Base)).
  - apply Zero; unfold drvNeed in Need; lia.
  - intro Mask; pose proof (driver_mask_coordinate t base size (address x) Need Fit Mask) as Bounds.
    rewrite address_value,Nat2Z.id in Bounds; [lia|unfold drvNeed in Need; lia].
Qed.
Print Assumptions driver_entry_zero.
End AguaLDriverEntryMemory.
