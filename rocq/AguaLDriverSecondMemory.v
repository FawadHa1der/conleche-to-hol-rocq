(** The second CALL's return-word store is outside the represented heap
    and the driver's saved words. This preserves the full source heap
    relation required by the in-place phase-B setup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLExternalMask AguaLExternalMemoryFrame AguaLDriverSavedWords AguaLDriverCallerWord
  AguaLDriverFirstState AguaLDriverNextState.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLExternalMask AguaLExternalMemoryFrame AguaLDriverSavedWords AguaLDriverCallerWord
  AguaLDriverFirstState AguaLDriverNextState.
Unset Implicit Arguments.
Module AguaLDriverSecondMemory.
Local Opaque Nat.pow abiSlot abiNeed driverNextState driverSecondState.
Theorem driver_second_heap t base size ip pp sp input pins target original d destination m :
  abiTabOk t=true -> AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  LayoutOk (abiLayout t base ip (List.length input) pp (List.length pins)) ->
  MemRel (abiLayout t base ip (List.length input) pp (List.length pins)) m (dmem d) ->
  regs d RSP=address (sp+8) ->
  MemRel (abiLayout t base ip (List.length input) pp (List.length pins)) m
    (dmem (driverSecondState d destination)).
Proof.
  intros Check Call Need Layout Memory Stack; rewrite (driver_second_memory d sp destination Stack).
  change (MemRel (abiLayout t base ip (List.length input) pp (List.length pins)) m
    (dmem (setMem d (store 8 (dmem d) (address sp) (U destination))))).
  eapply external_memory_frame; [exact Layout|exact Memory| |apply frame_store|apply store_ownership].
  eapply driver_abi_return_word; [exact Check|exact Call|unfold drvNeed in Need; lia].
Qed.
Theorem driver_second_saved t base size ip pp sp input pins target original d destination :
  AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  regs d RSP=address (sp+8) -> DriverWords t base (regs original R15) target (dmem d) ->
  DriverWords t base (regs original R15) target (dmem (driverSecondState d destination)).
Proof.
  intros Call Need Stack Saved; rewrite (driver_second_memory d sp destination Stack).
  eapply driver_words_frame; [|exact Saved].
  apply driver_saved_store_frame; eapply driver_saved_caller_mask; eassumption.
Qed.
Print Assumptions driver_second_heap.
Print Assumptions driver_second_saved.
End AguaLDriverSecondMemory.
